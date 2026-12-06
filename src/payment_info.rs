//! Exchange of payment data between the UIs of two contacts.
//!
//! UIs that support payments need to tell each other
//! e.g. to which wallet money for the user has to be sent.
//! This is done by hidden messages in the 1:1 chat:
//!
//! - [`send_payment_info`] sends a text as a hidden message
//!   that is marked by the `Chat-Payment-Info` header.
//!   It is sent end-to-end encrypted and signed only,
//!   so that the receiver knows that it comes from the owner of the key of the contact.
//! - Received messages with the header are hidden as well;
//!   if they are encrypted and signed, [`EventType::IncomingPaymentInfo`] is emitted
//!   and the UI reads the text of the message.
//! - [`add_payment_notice`] adds a local notice to the chat
//!   telling the user what happened or what is missing.
//!
//! The core does not interpret the text, the format is up to the UIs.
//! Other clients show the text as a normal message,
//! it should therefore start with an explanation for humans.

use anyhow::{Result, ensure};

use crate::chat::{self, Chat, ChatId};
use crate::constants::Chattype;
use crate::contact::{Contact, ContactId};
use crate::context::Context;
use crate::message::{Message, MsgId};
use crate::mimeparser::SystemMessage;
use crate::param::Param;
use crate::tools::time;

/// Maximum size of the text of a payment info message.
const MAX_TEXT_LEN: usize = 4096;

/// Sends `text` as a hidden message exchanging payment data to the 1:1 chat.
///
/// Fails if the chat is not an end-to-end encrypted 1:1 chat.
pub async fn send_payment_info(context: &Context, chat_id: ChatId, text: &str) -> Result<MsgId> {
    ensure!(!text.is_empty(), "No payment info");
    ensure!(text.len() <= MAX_TEXT_LEN, "Payment info is too long");
    let chat = Chat::load_from_db(context, chat_id).await?;
    ensure!(
        chat.typ == Chattype::Single && !chat.is_self_talk() && !chat.is_device_talk(),
        "Payment info can be sent to 1:1 chats only"
    );
    ensure!(
        chat.is_encrypted(context).await?,
        "Payment info can be sent end-to-end encrypted only"
    );

    let mut msg = Message::new_text(text.to_string());
    msg.hidden = true;
    msg.param.set_int(Param::PaymentInfo, 1);
    chat::send_msg(context, chat_id, &mut msg).await
}

/// Adds a local notice about the exchange of payment data to the chat.
///
/// The notice is an info message with the type [`SystemMessage::PaymentNotice`],
/// it is not sent to anyone.
pub async fn add_payment_notice(context: &Context, chat_id: ChatId, text: &str) -> Result<MsgId> {
    ensure!(!chat_id.is_special(), "Invalid chat");
    chat::add_info_msg_with_cmd(
        context,
        chat_id,
        text,
        SystemMessage::PaymentNotice,
        None,
        time(),
        None,
        None,
        None,
        None,
    )
    .await
}

/// Returns the upper-case hex fingerprint of the OpenPGP key of the contact,
/// `None` if the contact has no key.
///
/// For [`ContactId::SELF`], the fingerprint of the own key is returned if there is one;
/// no key is generated.
pub async fn get_key_fingerprint(
    context: &Context,
    contact_id: ContactId,
) -> Result<Option<String>> {
    if contact_id == ContactId::SELF {
        return Ok(crate::key::self_fingerprint_opt(context)
            .await?
            .map(|fingerprint| fingerprint.to_string()));
    }
    let contact = Contact::get_by_id(context, contact_id).await?;
    Ok(contact.fingerprint().map(|fingerprint| fingerprint.hex()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::EventType;
    use crate::chat::get_chat_msgs;
    use crate::test_utils::TestContextManager;

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_payment_info_is_hidden_and_reported() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = &tcm.alice().await;
        let bob = &tcm.bob().await;
        let alice_chat = alice.create_chat(bob).await;
        let bob_chat = bob.create_chat(alice).await;
        let alice_msgs = get_chat_msgs(alice, alice_chat.id).await?.len();
        let bob_msgs = get_chat_msgs(bob, bob_chat.id).await?.len();

        let sent_id = send_payment_info(alice, alice_chat.id, "info\ndcpay:info?v=1").await?;
        let sent = alice.pop_sent_msg().await;
        assert!(!sent.payload().contains("dcpay"));
        assert!(!sent.payload().contains("Chat-Payment-Info"));
        assert_eq!(get_chat_msgs(alice, alice_chat.id).await?.len(), alice_msgs);
        assert!(Message::load_from_db(alice, sent_id).await?.hidden);

        bob.evtracker.clear_events();
        bob.recv_msg_hidden(&sent).await;
        let event = bob
            .evtracker
            .get_matching(|evt| matches!(evt, EventType::IncomingPaymentInfo { .. }))
            .await;
        let EventType::IncomingPaymentInfo { chat_id, msg_id } = event else {
            unreachable!();
        };
        assert_eq!(chat_id, bob_chat.id);
        let msg = Message::load_from_db(bob, msg_id).await?;
        assert!(msg.hidden);
        assert!(msg.get_showpadlock());
        assert_eq!(msg.get_text(), "info\ndcpay:info?v=1");
        assert_eq!(get_chat_msgs(bob, bob_chat.id).await?.len(), bob_msgs);

        // A second device of the sender hides the message without reporting it.
        let alice2 = &tcm.alice().await;
        alice2.evtracker.clear_events();
        alice2.recv_msg_hidden(&sent).await;
        alice2.emit_event(EventType::Info("done".to_string()));
        let event = alice2
            .evtracker
            .get_matching(|evt| {
                matches!(
                    evt,
                    EventType::IncomingPaymentInfo { .. } | EventType::Info(_)
                )
            })
            .await;
        assert!(matches!(event, EventType::Info(_)));
        Ok(())
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_payment_info_needs_encryption() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = &tcm.alice().await;
        let bob = &tcm.bob().await;
        let chat = alice.create_email_chat(bob).await;
        assert!(
            send_payment_info(alice, chat.id, "dcpay:info?v=1")
                .await
                .is_err()
        );

        // An unencrypted message with the header is hidden, but not reported.
        bob.allow_unencrypted().await?;
        bob.evtracker.clear_events();
        crate::receive_imf::receive_imf(
            bob,
            b"From: alice@example.org\n\
              To: bob@example.net\n\
              Message-ID: <payment-info@example.org>\n\
              Chat-Version: 1.0\n\
              Chat-Payment-Info: 1\n\
              Date: Sun, 22 Mar 2020 22:37:57 +0000\n\
              \n\
              dcpay:info?v=1\n",
            false,
        )
        .await?;
        bob.emit_event(EventType::Info("done".to_string()));
        let event = bob
            .evtracker
            .get_matching(|evt| {
                matches!(
                    evt,
                    EventType::IncomingPaymentInfo { .. }
                        | EventType::IncomingMsg { .. }
                        | EventType::Info(_)
                )
            })
            .await;
        assert!(matches!(event, EventType::Info(_)));
        Ok(())
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_payment_notice() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = &tcm.alice().await;
        let bob = &tcm.bob().await;
        let chat = alice.create_chat(bob).await;
        let msg_id = add_payment_notice(alice, chat.id, "Tap here").await?;
        let msg = Message::load_from_db(alice, msg_id).await?;
        assert!(msg.is_info());
        assert_eq!(msg.get_info_type(), SystemMessage::PaymentNotice);
        assert_eq!(msg.get_text(), "Tap here");
        Ok(())
    }
}

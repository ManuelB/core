//! Proof that the OpenPGP key of a user belongs to the holder of a government ID.
//!
//! The PDF417 barcode on the back of Virginia driver's licenses and ID cards
//! is signed by the Virginia DMV. [`create_identity_proof`] creates a zero-knowledge proof
//! (a STARK, see the crate `zkid-stark`) for the statement
//! "the creator knows a barcode signed by the Virginia DMV with this family name,
//! this given name and this expiration date, and binds it to this key fingerprint".
//! Neither the barcode nor the signature are disclosed, stored or sent.
//!
//! The proof is distributed automatically:
//!
//! - It is sent as the attachment of a hidden message with the `Chat-Identity-Proof` header
//!   to the accepted end-to-end encrypted 1:1 chats, at once to the recently used ones
//!   and to the others with the next message that is sent to them.
//! - Receivers verify the proof and store it for the key it is bound to.
//!   Proofs are self-authenticating, it does not matter who delivers them.
//! - [`get_identity_proof`] returns the proven name for a contact,
//!   [`crate::contact::Contact::get_key_certifiers`] reports [`CERTIFIER_US_VA_LICENSE`].
//!
//! Limits: the barcode is static, so the proof shows that its creator had access
//! to the barcode of the card once, not that they hold the card.
//! It is therefore weaker than a certification with an eID
//! and reported as a certifier of its own.

use anyhow::{Context as _, Result, bail, ensure};

use crate::chat::{self, Chat, ChatId};
use crate::constants::{Blocked, Chattype};
use crate::contact::ContactId;
use crate::context::Context;
use crate::events::EventType;
use crate::log::warn;
use crate::message::{Message, MsgId, Viewtype};
use crate::param::Param;
use crate::tools::time;

/// ID reported by [`crate::contact::Contact::get_key_certifiers`]
/// for keys with a valid proof of identity with a Virginia driver's license or ID card.
pub const CERTIFIER_US_VA_LICENSE: &str = "us-va-license";

/// Value of [`Param::PaymentInfo`] marking the hidden message with the proof.
pub(crate) const PARAM_VALUE: i32 = 2;

/// Name of the attachment.
const FILE_NAME: &str = "identity-proof.zkid";

/// Text of the message, shown by clients that do not know the header.
const MESSAGE_TEXT: &str = "This message contains a zero-knowledge proof \
     that my encryption key belongs to the holder of a government ID. \
     Your app cannot check it yet.";

/// Number of chats the proof is sent to at once when it is created.
const MAX_CHATS_AT_ONCE: usize = 50;

/// What a proof of identity states about the holder of a key.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdentityProof {
    /// Issuer of the ID card, e.g. `US-VA`.
    pub issuer: String,
    /// Family name as on the card.
    pub family_name: String,
    /// First given name as on the card.
    pub given_name: String,
    /// Expiration date of the card, `YYYYMMDD`.
    pub expires: String,
}

impl IdentityProof {
    /// Returns issuer, family name, given name and expiration date.
    pub fn into_strings(self) -> Vec<String> {
        vec![self.issuer, self.family_name, self.given_name, self.expires]
    }
}

/// Creates the tables if needed.
///
/// They are not created by a migration,
/// so that they do not conflict with migrations added to chatmail core later.
async fn ensure_tables(context: &Context) -> Result<()> {
    context
        .sql
        .execute(
            "CREATE TABLE IF NOT EXISTS identity_proofs (
                 fingerprint TEXT PRIMARY KEY, -- Upper-case fingerprint of the key.
                 issuer TEXT NOT NULL,
                 family_name TEXT NOT NULL,
                 given_name TEXT NOT NULL,
                 expires TEXT NOT NULL, -- Expiration date of the card, YYYYMMDD.
                 created INTEGER NOT NULL, -- Timestamp of storing the proof.
                 proof BLOB NOT NULL
             ) STRICT",
            (),
        )
        .await?;
    context
        .sql
        .execute(
            "CREATE TABLE IF NOT EXISTS identity_proofs_sent (
                 chat_id INTEGER PRIMARY KEY,
                 created INTEGER NOT NULL -- `created` of the own proof that was sent.
             ) STRICT",
            (),
        )
        .await?;
    Ok(())
}

/// Returns the current date as `YYYYMMDD`.
fn today() -> String {
    chrono::DateTime::from_timestamp(time(), 0)
        .unwrap_or_default()
        .format("%Y%m%d")
        .to_string()
}

/// Verifies the proof and stores it for the key it is bound to.
async fn save_proof(context: &Context, proof: Vec<u8>) -> Result<(String, IdentityProof)> {
    let (claim, proof) = tokio::task::spawn_blocking(move || {
        let claim = zkid_stark::verify(&proof);
        (claim, proof)
    })
    .await?;
    let claim = claim.context("Identity proof is not valid")?;
    ensure!(claim.expires >= today(), "The ID card is expired");
    let fingerprint = hex::encode_upper(&claim.fingerprint);

    ensure_tables(context).await?;
    context
        .sql
        .execute(
            "INSERT OR REPLACE INTO identity_proofs
             (fingerprint, issuer, family_name, given_name, expires, created, proof)
             VALUES (?, ?, ?, ?, ?, ?, ?)",
            (
                &fingerprint,
                &claim.issuer,
                &claim.family_name,
                &claim.given_name,
                &claim.expires,
                time(),
                proof,
            ),
        )
        .await?;
    Ok((
        fingerprint,
        IdentityProof {
            issuer: claim.issuer,
            family_name: claim.family_name,
            given_name: claim.given_name,
            expires: claim.expires,
        },
    ))
}

/// Creates a proof that the own key belongs to the holder of the ID card with the barcode
/// and distributes it to the contacts.
///
/// `barcode` is the content of the PDF417 barcode of a Virginia driver's license or ID card
/// issued since 2023. It is used for creating the proof only.
pub async fn create_identity_proof(context: &Context, barcode: &[u8]) -> Result<IdentityProof> {
    let fingerprint = crate::key::self_fingerprint(context).await?.to_string();
    let fingerprint_bytes = hex::decode(&fingerprint)?;
    let barcode = barcode.to_vec();
    let (proof, _claim) =
        tokio::task::spawn_blocking(move || zkid_stark::prove(&barcode, &fingerprint_bytes))
            .await?
            .map_err(|err| anyhow::anyhow!("Cannot create identity proof: {err}"))?;

    let (saved_fingerprint, identity_proof) = save_proof(context, proof).await?;
    ensure!(saved_fingerprint == fingerprint, "Proof is for another key");
    context.emit_event(EventType::ContactsChanged(Some(ContactId::SELF)));

    let chat_ids: Vec<ChatId> = context
        .sql
        .query_map_vec(
            "SELECT c.id
             FROM chats c
             WHERE c.type=? AND c.blocked=? AND c.id>9
             ORDER BY (SELECT MAX(m.timestamp) FROM msgs m WHERE m.chat_id=c.id) DESC
             LIMIT ?",
            (Chattype::Single, Blocked::Not, MAX_CHATS_AT_ONCE),
            |row| {
                let chat_id: ChatId = row.get(0)?;
                Ok(chat_id)
            },
        )
        .await?;
    for chat_id in chat_ids {
        send_to_chat_or_log(context, chat_id).await;
    }
    Ok(identity_proof)
}

/// Sends the proof for the own key to the chat
/// if there is one, the chat is suitable and it was not sent before.
async fn send_to_chat(context: &Context, chat_id: ChatId) -> Result<()> {
    if chat_id.is_special() || !context.sql.table_exists("identity_proofs").await? {
        return Ok(());
    }
    let Some(fingerprint) = crate::key::self_fingerprint_opt(context).await? else {
        return Ok(());
    };
    let Some((created, proof)) = context
        .sql
        .query_row_optional(
            "SELECT created, proof FROM identity_proofs WHERE fingerprint=? AND expires>=?",
            (fingerprint, today()),
            |row| {
                let created: i64 = row.get(0)?;
                let proof: Vec<u8> = row.get(1)?;
                Ok((created, proof))
            },
        )
        .await?
    else {
        return Ok(());
    };
    if context
        .sql
        .exists(
            "SELECT COUNT(*) FROM identity_proofs_sent WHERE chat_id=? AND created=?",
            (chat_id, created),
        )
        .await?
    {
        return Ok(());
    }

    let chat = Chat::load_from_db(context, chat_id).await?;
    if chat.typ != Chattype::Single
        || chat.blocked != Blocked::Not
        || chat.is_self_talk()
        || chat.is_device_talk()
        || !chat.is_encrypted(context).await?
    {
        return Ok(());
    }

    // Marked first: a failure must not lead to sending the proof again and again.
    context
        .sql
        .execute(
            "INSERT OR REPLACE INTO identity_proofs_sent (chat_id, created) VALUES (?, ?)",
            (chat_id, created),
        )
        .await?;
    let mut msg = Message::new(Viewtype::File);
    msg.set_text(MESSAGE_TEXT.to_string());
    msg.set_file_from_bytes(context, FILE_NAME, &proof, Some("application/octet-stream"))?;
    msg.hidden = true;
    msg.param.set_int(Param::PaymentInfo, PARAM_VALUE);
    Box::pin(chat::send_msg(context, chat_id, &mut msg)).await?;
    Ok(())
}

/// Sends the proof for the own key to the chat if needed, logging errors only.
pub(crate) async fn send_to_chat_or_log(context: &Context, chat_id: ChatId) {
    if let Err(err) = send_to_chat(context, chat_id).await {
        warn!(context, "Cannot send identity proof to {chat_id}: {err:#}.");
    }
}

/// Verifies and stores the proof attached to the hidden message.
async fn receive(context: &Context, msg_id: MsgId) -> Result<()> {
    let msg = Message::load_from_db(context, msg_id).await?;
    let path = msg.get_file(context).context("No attachment")?;
    let len = tokio::fs::metadata(&path).await?.len();
    ensure!(
        len <= zkid_stark::MAX_PROOF_LEN as u64,
        "Identity proof is too large"
    );
    let proof = tokio::fs::read(&path).await?;

    // Proofs for unknown keys are of no use.
    let claimed_fingerprint = zkid_stark::fingerprint(&proof)
        .map(hex::encode_upper)
        .context("Malformed identity proof")?;
    let is_own = crate::key::self_fingerprint_opt(context).await? == Some(&claimed_fingerprint);
    if !is_own
        && !context
            .sql
            .exists(
                "SELECT COUNT(*) FROM contacts WHERE fingerprint=?",
                (&claimed_fingerprint,),
            )
            .await?
    {
        bail!("Identity proof is for an unknown key");
    }

    let (fingerprint, _identity_proof) = save_proof(context, proof).await?;
    if is_own && msg.from_id == ContactId::SELF {
        // Another device of the user sent the proof to this chat.
        let created: i64 = context
            .sql
            .query_get_value(
                "SELECT created FROM identity_proofs WHERE fingerprint=?",
                (&fingerprint,),
            )
            .await?
            .unwrap_or_default();
        context
            .sql
            .execute(
                "INSERT OR REPLACE INTO identity_proofs_sent (chat_id, created) VALUES (?, ?)",
                (msg.chat_id, created),
            )
            .await?;
    }
    context.emit_event(EventType::ContactsChanged(None));
    Ok(())
}

/// Verifies and stores the proof attached to the hidden message, logging errors only.
pub(crate) async fn receive_or_log(context: &Context, msg_id: MsgId) {
    if let Err(err) = receive(context, msg_id).await {
        warn!(context, "Cannot use identity proof of {msg_id}: {err:#}.");
    }
}

/// Returns what is proven about the holder of the key of the contact,
/// `None` if there is no proof or the ID card is expired.
///
/// For [`ContactId::SELF`], the proof for the own key is returned.
pub async fn get_identity_proof(
    context: &Context,
    contact_id: ContactId,
) -> Result<Option<IdentityProof>> {
    if contact_id.is_special() && contact_id != ContactId::SELF {
        return Ok(None);
    }
    if !context.sql.table_exists("identity_proofs").await? {
        return Ok(None);
    }
    let Some(fingerprint) = crate::payment_info::get_key_fingerprint(context, contact_id).await?
    else {
        return Ok(None);
    };
    context
        .sql
        .query_row_optional(
            "SELECT issuer, family_name, given_name, expires
             FROM identity_proofs
             WHERE fingerprint=? AND expires>=?",
            (fingerprint, today()),
            |row| {
                Ok(IdentityProof {
                    issuer: row.get(0)?,
                    family_name: row.get(1)?,
                    given_name: row.get(2)?,
                    expires: row.get(3)?,
                })
            },
        )
        .await
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chat::get_chat_msgs;
    use crate::contact::Contact;
    use crate::test_utils::TestContextManager;

    /// Sample of the Virginia DMV for a fictitious person, valid until 2031.
    const SAMPLE: &[u8] = include_bytes!("../zkid/statement/test-data/va-sample-dl.bin");

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_identity_proof_is_created_and_distributed() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = &tcm.alice().await;
        let bob = &tcm.bob().await;
        let fiona = &tcm.fiona().await;
        let alice_chat = alice.create_chat(bob).await;
        let bob_chat = bob.create_chat(alice).await;
        let alice_msgs = get_chat_msgs(alice, alice_chat.id).await?.len();
        let bob_msgs = get_chat_msgs(bob, bob_chat.id).await?.len();

        assert_eq!(get_identity_proof(alice, ContactId::SELF).await?, None);
        let proof = create_identity_proof(alice, SAMPLE).await?;
        assert_eq!(proof.issuer, "US-VA");
        assert_eq!(proof.family_name, "REYES");
        assert_eq!(proof.given_name, "RICHARD");
        assert_eq!(proof.expires, "20310105");
        assert_eq!(
            get_identity_proof(alice, ContactId::SELF).await?,
            Some(proof.clone())
        );
        let alice_self = Contact::get_by_id(alice, ContactId::SELF).await?;
        assert!(
            alice_self
                .get_key_certifiers(alice)
                .await?
                .contains(&CERTIFIER_US_VA_LICENSE)
        );

        // The existing chat got the proof as a hidden, encrypted message.
        let sent = alice.pop_sent_msg().await;
        assert!(!sent.payload().contains("Chat-Identity-Proof"));
        assert!(!sent.payload().contains("REYES"));
        assert_eq!(get_chat_msgs(alice, alice_chat.id).await?.len(), alice_msgs);

        let bob_alice = bob.add_or_lookup_contact(alice).await;
        assert_eq!(get_identity_proof(bob, bob_alice.id).await?, None);
        let received = bob.recv_msg_hidden(&sent).await;
        assert!(received.hidden);
        assert_eq!(get_chat_msgs(bob, bob_chat.id).await?.len(), bob_msgs);
        assert_eq!(
            get_identity_proof(bob, bob_alice.id).await?,
            Some(proof.clone())
        );
        let bob_alice = Contact::get_by_id(bob, bob_alice.id).await?;
        assert_eq!(
            bob_alice.get_key_certifiers(bob).await?,
            vec![CERTIFIER_US_VA_LICENSE]
        );

        // Nothing is sent a second time to the same chat ...
        let sent = alice.send_text(alice_chat.id, "hi").await;
        assert!(sent.payload().len() < 100_000);
        assert!(alice.pop_sent_msg_opt().await.is_none());

        // ... but a chat created later gets the proof with the first message.
        let fiona_chat = alice.create_chat(fiona).await;
        let mut msg = Message::new_text("hello".to_string());
        chat::send_msg(alice, fiona_chat.id, &mut msg).await?;
        let first = alice.pop_sent_msg().await;
        let second = alice.pop_sent_msg().await;
        let fiona_alice = fiona.add_or_lookup_contact(alice).await;
        assert_eq!(get_identity_proof(fiona, fiona_alice.id).await?, None);
        fiona.recv_msg_opt(&first).await;
        fiona.recv_msg_opt(&second).await;
        let fiona_chat = fiona.get_chat(alice).await;
        // only the text is shown, besides the notice about encryption
        assert_eq!(get_chat_msgs(fiona, fiona_chat.id).await?.len(), 2);
        assert_eq!(
            get_identity_proof(fiona, fiona_alice.id).await?,
            Some(proof)
        );

        // A proof for another key says nothing about the sender: Bob has no proof.
        let fiona_bob = fiona.add_or_lookup_contact(bob).await;
        assert_eq!(get_identity_proof(fiona, fiona_bob.id).await?, None);
        Ok(())
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_identity_proof_needs_signed_barcode() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = &tcm.alice().await;
        let mut forged = SAMPLE.to_vec();
        let pos = forged
            .windows(5)
            .position(|window| window == b"REYES")
            .unwrap();
        forged[pos..pos + 5].copy_from_slice(b"SMITH");
        assert!(create_identity_proof(alice, &forged).await.is_err());
        assert!(create_identity_proof(alice, b"no barcode").await.is_err());
        assert_eq!(get_identity_proof(alice, ContactId::SELF).await?, None);
        Ok(())
    }
}

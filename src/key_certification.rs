//! Certifications of OpenPGP keys by trusted third parties.
//!
//! Services like <https://pgp.governikus.de> certify
//! that a key with a given User ID belongs to an identified person
//! by adding a third-party signature to the User ID of the key.
//!
//! OpenPGP keys of contacts are stored in the `public_keys` table
//! without third-party signatures, as most of the code
//! (and other chatmail clients) expect keys with self-signatures only.
//! Certifications by trusted certifiers are therefore verified when they are seen
//! and the result is stored separately in the `key_certifications` table:
//!
//! - when a key is attached to a message as `application/pgp-keys`, e.g. by classic email clients
//! - when a message contains a `Chat-Key-Certification` header;
//!   this header is added to outgoing messages if the own key is certified
//!   and contains the primary key, the certified User IDs, their self-signatures
//!   and the certifications, but no subkeys.
//!
//! Certifications do not depend on the message they come from, they are self-authenticating:
//! they bind a User ID to the fingerprint of a key.

use std::sync::LazyLock;

use anyhow::{Context as _, Result};
use pgp::composed::{SignedKeyDetails, SignedPublicKey, SignedSecretKey};
use pgp::packet::{PublicKey, Signature, SignatureType};
use pgp::types::{KeyDetails, SignedUser, Tag};

use crate::contact::{Contact, ContactId};
use crate::context::Context;
use crate::events::EventType;
use crate::key::DcKey;
use crate::log::warn;
use crate::tools::time;

/// Maximum accepted size of the `Chat-Key-Certification` header value.
const MAX_HEADER_LEN: usize = 64 * 1024;

/// A third party whose certifications are trusted.
struct TrustedCertifier {
    /// Stable ID of the certifier, used in the database and in the APIs.
    id: &'static str,

    /// Key used for certifying.
    key: SignedPublicKey,
}

/// ID of the certifier <https://pgp.governikus.de>,
/// certifying keys of persons identified by their German eID.
pub const CERTIFIER_GOVERNIKUS: &str = "governikus";

/// ID of the certifier used in tests.
#[cfg(test)]
pub(crate) const CERTIFIER_TEST: &str = "test-certifier";

static TRUSTED_CERTIFIERS: LazyLock<Vec<TrustedCertifier>> = LazyLock::new(|| {
    #[cfg_attr(not(test), allow(unused_mut))]
    let mut keys = vec![(
        CERTIFIER_GOVERNIKUS,
        // Fingerprint 864E8B951ECFC04AF2BB233E5E5CCCB4A4BF43D7
        include_str!("../assets/trusted-certifiers/governikus.asc"),
    )];
    #[cfg(test)]
    keys.push((
        CERTIFIER_TEST,
        include_str!("../test-data/key/test-certifier-public.asc"),
    ));

    keys.into_iter()
        .filter_map(|(id, armored)| {
            let key = SignedPublicKey::from_asc(armored).ok();
            debug_assert!(key.is_some(), "cannot parse key of certifier {id}");
            Some(TrustedCertifier { id, key: key? })
        })
        .collect()
});

/// Valid certification of a key by a trusted certifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct KeyCertification {
    /// ID of the certifier, e.g. [`CERTIFIER_GOVERNIKUS`].
    pub certifier: &'static str,

    /// Upper-case hex fingerprint of the certified key.
    pub fingerprint: String,

    /// The certified User ID, usually `Name <addr>`.
    pub user_id: String,

    /// Lower-case email address from the certified User ID, empty if there is none.
    pub addr: String,

    /// Timestamp of the certification.
    pub created: i64,

    /// Timestamp when the certification expires, 0 if it does not expire.
    pub expires: i64,
}

/// Returns true if the signature claims to be issued by the given key
/// or does not tell anything about the issuer.
fn is_issued_by(signature: &Signature, key: &impl KeyDetails) -> bool {
    let fingerprints = signature.issuer_fingerprint();
    let key_ids = signature.issuer_key_id();
    if fingerprints.is_empty() && key_ids.is_empty() {
        return true;
    }
    let fingerprint = key.fingerprint();
    let key_id = key.legacy_key_id();
    fingerprints.iter().any(|f| **f == fingerprint) || key_ids.iter().any(|k| **k == key_id)
}

/// Removes third-party signatures from the User IDs of the key
/// and returns them separately.
///
/// Third-party signatures cannot be verified with the key itself,
/// so that e.g. `SignedPublicKey::verify_bindings()` fails for keys having them.
/// User IDs without self-signature are removed from the key.
pub(crate) fn split_third_party_certifications(
    mut key: SignedPublicKey,
) -> (SignedPublicKey, Vec<SignedUser>) {
    let mut users = Vec::new();
    let mut third_party = Vec::new();
    for SignedUser { id, signatures } in std::mem::take(&mut key.details.users) {
        let (own, other): (Vec<Signature>, Vec<Signature>) = signatures
            .into_iter()
            .partition(|signature| is_issued_by(signature, &key.primary_key));
        if !other.is_empty() {
            third_party.push(SignedUser {
                id: id.clone(),
                signatures: other,
            });
        }
        if !own.is_empty() {
            users.push(SignedUser {
                id,
                signatures: own,
            });
        }
    }
    key.details.users = users;
    (key, third_party)
}

/// Extracts the lower-case email address from a User ID like `Name (Comment) <addr>`.
fn addr_from_user_id(user_id: &str) -> String {
    let addr = match (user_id.rfind('<'), user_id.rfind('>')) {
        (Some(start), Some(end)) if start < end => user_id.get(start.saturating_add(1)..end),
        _ => Some(user_id),
    }
    .unwrap_or_default()
    .trim();
    if addr.contains('@') && !addr.contains(char::is_whitespace) {
        addr.to_lowercase()
    } else {
        String::new()
    }
}

/// Returns the valid certifications by trusted certifiers
/// for the given User IDs of the key with the given primary key,
/// together with the signatures proving them.
///
/// For each User ID and certifier, the newest certification counts
/// unless the certifier revoked it afterwards.
/// Expired certifications are returned as well, see [`KeyCertification::expires`].
fn verify_certifications(
    primary_key: &PublicKey,
    users: &[SignedUser],
) -> Vec<(KeyCertification, Signature)> {
    let mut res = Vec::new();
    for user in users {
        for certifier in TRUSTED_CERTIFIERS.iter() {
            let certifier_key = &certifier.key.primary_key;
            if certifier_key.fingerprint() == primary_key.fingerprint() {
                // Certifying the own key does not tell anything.
                continue;
            }
            let mut certification: Option<&Signature> = None;
            let mut revoked_at = None;
            for signature in &user.signatures {
                if !is_issued_by(signature, certifier_key)
                    || signature
                        .verify_third_party_certification(
                            primary_key,
                            certifier_key,
                            Tag::UserId,
                            &user.id,
                        )
                        .is_err()
                {
                    continue;
                }
                let Some(created) = signature.created() else {
                    continue;
                };
                if signature.typ() == Some(SignatureType::CertRevocation) {
                    revoked_at = revoked_at.max(Some(created));
                } else if certification.is_none_or(|c| c.created() < Some(created)) {
                    certification = Some(signature);
                }
            }
            let Some(signature) = certification else {
                continue;
            };
            let Some(created) = signature.created() else {
                continue;
            };
            if revoked_at.is_some_and(|revoked_at| revoked_at >= created) {
                continue;
            }
            let created = i64::from(created.as_secs());
            let expires = match signature.signature_expiration_time() {
                Some(duration) if duration.as_secs() > 0 => {
                    created.saturating_add(i64::from(duration.as_secs()))
                }
                _ => 0,
            };
            let user_id = String::from_utf8_lossy(user.id.id()).to_string();
            res.push((
                KeyCertification {
                    certifier: certifier.id,
                    fingerprint: crate::key::Fingerprint::from(primary_key.fingerprint()).hex(),
                    addr: addr_from_user_id(&user_id),
                    user_id,
                    created,
                    expires,
                },
                signature.clone(),
            ));
        }
    }
    res
}

/// Returns the valid certifications of a public key by trusted certifiers.
///
/// The key must be given as it was received, i.e. before
/// [`split_third_party_certifications`] is applied.
pub(crate) fn certifications_of_public_key(key: &SignedPublicKey) -> Vec<KeyCertification> {
    verify_certifications(&key.primary_key, &key.details.users)
        .into_iter()
        .map(|(certification, _signature)| certification)
        .collect()
}

/// Returns the value for the `Chat-Key-Certification` header
/// if the own key is certified by a trusted certifier.
///
/// The value is a base64-encoded OpenPGP certificate consisting of the primary key
/// and the certified User IDs with the newest self-signature and the certifications.
/// Spaces are inserted so that the header can be folded.
pub(crate) fn certification_header_value(secret_key: &SignedSecretKey) -> Option<String> {
    let primary_key = secret_key.primary_key.public_key();

    let mut users = Vec::new();
    for user in &secret_key.details.users {
        let certifications = verify_certifications(primary_key, std::slice::from_ref(user));
        if certifications.is_empty() {
            continue;
        }
        let self_signature = user
            .signatures
            .iter()
            .filter(|signature| {
                is_issued_by(*signature, primary_key)
                    && signature.typ() != Some(SignatureType::CertRevocation)
                    && signature
                        .verify_certification(primary_key, Tag::UserId, &user.id)
                        .is_ok()
            })
            .max_by_key(|signature| signature.created());
        let signatures = self_signature
            .cloned()
            .into_iter()
            .chain(
                certifications
                    .into_iter()
                    .map(|(_certification, signature)| signature),
            )
            .collect();
        users.push(SignedUser {
            id: user.id.clone(),
            signatures,
        });
    }
    if users.is_empty() {
        return None;
    }

    let certificate = SignedPublicKey {
        primary_key: primary_key.clone(),
        details: SignedKeyDetails {
            revocation_signatures: vec![],
            direct_signatures: vec![],
            users,
            user_attributes: vec![],
        },
        public_subkeys: vec![],
    };
    let mut value = String::new();
    for (i, c) in certificate.to_base64().chars().enumerate() {
        if i > 0 && i % 72 == 0 {
            value.push(' ');
        }
        value.push(c);
    }
    Some(value)
}

/// Creates the table for the certifications if needed.
///
/// The table is not created by a migration,
/// so that it does not conflict with migrations added to chatmail core later.
async fn ensure_table(context: &Context) -> Result<()> {
    context
        .sql
        .execute(
            "CREATE TABLE IF NOT EXISTS key_certifications (
                 fingerprint TEXT NOT NULL, -- Upper-case fingerprint of the certified key.
                 certifier TEXT NOT NULL, -- ID of the trusted certifier.
                 user_id TEXT NOT NULL, -- Certified User ID.
                 addr TEXT NOT NULL, -- Lower-case address from the User ID or empty.
                 created INTEGER NOT NULL, -- Timestamp of the certification.
                 expires INTEGER NOT NULL, -- Timestamp of the expiration, 0 for never.
                 PRIMARY KEY (fingerprint, certifier, user_id)
             ) STRICT",
            (),
        )
        .await?;
    Ok(())
}

/// Verifies the certifications of the public key by trusted certifiers
/// and stores the valid ones.
///
/// The key must be given as it was received, i.e. before
/// [`split_third_party_certifications`] is applied.
/// It does not matter where the key comes from as certifications are self-authenticating.
pub(crate) async fn save_key_certifications(
    context: &Context,
    key: &SignedPublicKey,
) -> Result<()> {
    let certifications = certifications_of_public_key(key);
    if certifications.is_empty() {
        return Ok(());
    }
    ensure_table(context).await?;
    let mut changed = false;
    for certification in certifications {
        let rows = context
            .sql
            .execute(
                "INSERT INTO key_certifications
                     (fingerprint, certifier, user_id, addr, created, expires)
                 VALUES (?, ?, ?, ?, ?, ?)
                 ON CONFLICT (fingerprint, certifier, user_id)
                 DO UPDATE SET created=excluded.created, expires=excluded.expires
                    WHERE excluded.created>created",
                (
                    &certification.fingerprint,
                    certification.certifier,
                    &certification.user_id,
                    &certification.addr,
                    certification.created,
                    certification.expires,
                ),
            )
            .await?;
        changed |= rows > 0;
    }
    if changed {
        context.emit_event(EventType::ContactsChanged(None));
    }
    Ok(())
}

/// Stores the certifications from a `Chat-Key-Certification` header.
pub(crate) async fn save_certification_header(context: &Context, value: &str) -> Result<()> {
    anyhow::ensure!(value.len() <= MAX_HEADER_LEN, "Header is too long");
    let key =
        SignedPublicKey::from_base64(value).context("Cannot decode key certification header")?;
    save_key_certifications(context, &key).await
}

/// Returns the IDs of the trusted certifiers, e.g. [`CERTIFIER_GOVERNIKUS`],
/// that certified the key of the contact.
///
/// For key-contacts, the certifications of their key count.
/// For address-contacts, the certifications of keys count
/// whose certified User ID contains the address of the contact.
/// Note that this tells that a certified key exists for the address,
/// not that messages from the address-contact are authentic.
pub(crate) async fn get_key_certifiers(
    context: &Context,
    contact: &Contact,
) -> Result<Vec<&'static str>> {
    let now = time();
    let is_valid = |expires: i64| expires == 0 || expires > now;

    let mut certifiers: Vec<String> = Vec::new();
    if contact.id == ContactId::SELF {
        // Do not use `load_self_secret_key()` here, it generates a key if there is none.
        let secret_key_bytes: Option<Vec<u8>> = context
            .sql
            .query_row_optional(
                "SELECT private_key
                 FROM keypairs
                 WHERE id=(SELECT value FROM config WHERE keyname='key_id')",
                (),
                |row| row.get(0),
            )
            .await?;
        if let Some(secret_key_bytes) = secret_key_bytes {
            let secret_key = SignedSecretKey::from_slice(&secret_key_bytes)?;
            let certifications = verify_certifications(
                secret_key.primary_key.public_key(),
                &secret_key.details.users,
            );
            certifiers.extend(
                certifications
                    .into_iter()
                    .filter(|(certification, _signature)| is_valid(certification.expires))
                    .map(|(certification, _signature)| certification.certifier.to_string()),
            );
        }
    } else if contact.id.is_special() {
        // No keys.
    } else if context.sql.table_exists("key_certifications").await? {
        let (column, value) = if let Some(fingerprint) = contact.fingerprint() {
            ("fingerprint", fingerprint.hex())
        } else {
            ("addr", contact.get_addr().to_lowercase())
        };
        if !value.is_empty() {
            certifiers = context
                .sql
                .query_map_vec(
                    &format!(
                        "SELECT DISTINCT certifier
                         FROM key_certifications
                         WHERE {column}=? AND (expires=0 OR expires>?)"
                    ),
                    (value, now),
                    |row| {
                        let certifier: String = row.get(0)?;
                        Ok(certifier)
                    },
                )
                .await?;
        }
    }

    // Report certifiers that are still trusted only, in a stable order.
    Ok(TRUSTED_CERTIFIERS
        .iter()
        .map(|certifier| certifier.id)
        .filter(|id| certifiers.iter().any(|certifier| certifier == id))
        .collect())
}

/// Imports the certifications of an own or received public key, logging errors only.
pub(crate) async fn save_key_certifications_or_log(context: &Context, key: &SignedPublicKey) {
    if let Err(err) = save_key_certifications(context, key).await {
        warn!(context, "Cannot save key certifications: {err:#}.");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chat;
    use crate::message::Message;
    use crate::receive_imf::receive_imf;
    use crate::test_utils::{TestContext, TestContextManager};

    const CAROL_FINGERPRINT: &str = "237F5A1AA1B543547C8934A03CDE45A1E0BE87FE";

    fn carol_public_key() -> SignedPublicKey {
        SignedPublicKey::from_asc(include_str!("../test-data/key/carol-certified-public.asc"))
            .unwrap()
    }

    fn carol_secret_key() -> SignedSecretKey {
        SignedSecretKey::from_asc(include_str!("../test-data/key/carol-certified-secret.asc"))
            .unwrap()
    }

    async fn carol() -> TestContext {
        let carol = TestContext::builder()
            .with_key_pair(carol_secret_key())
            .with_address("carol-certified@example.org".to_string())
            .with_id_offset(8000)
            .build(None)
            .await;
        carol.allow_unencrypted().await.unwrap();
        carol
    }

    #[test]
    fn test_trusted_certifiers() {
        let governikus = TRUSTED_CERTIFIERS
            .iter()
            .find(|certifier| certifier.id == CERTIFIER_GOVERNIKUS)
            .unwrap();
        assert_eq!(
            governikus.key.dc_fingerprint().hex(),
            "864E8B951ECFC04AF2BB233E5E5CCCB4A4BF43D7"
        );
        assert_eq!(TRUSTED_CERTIFIERS.len(), 2);
    }

    /// Checks a real key if the environment variable `DC_TEST_CERTIFIED_KEY`
    /// is set to the path of an ASCII-armored public key certified by Governikus.
    #[test]
    fn test_real_governikus_certification() {
        let Ok(path) = std::env::var("DC_TEST_CERTIFIED_KEY") else {
            return;
        };
        let key = SignedPublicKey::from_asc(&std::fs::read_to_string(path).unwrap()).unwrap();
        let certifications = certifications_of_public_key(&key);
        println!(
            "certifications: {:?}",
            certifications
                .iter()
                .map(|c| (c.certifier, c.created, c.expires, c.addr.is_empty()))
                .collect::<Vec<_>>()
        );
        assert!(
            certifications
                .iter()
                .any(|c| c.certifier == CERTIFIER_GOVERNIKUS && !c.addr.is_empty())
        );
        let (stripped, _third_party) = split_third_party_certifications(key);
        stripped.verify_bindings().unwrap();
    }

    #[test]
    fn test_addr_from_user_id() {
        assert_eq!(
            addr_from_user_id("Carol Certified (comment) <Carol@Example.org>"),
            "carol@example.org"
        );
        assert_eq!(
            addr_from_user_id("<carol@example.org>"),
            "carol@example.org"
        );
        assert_eq!(addr_from_user_id("carol@example.org"), "carol@example.org");
        assert_eq!(addr_from_user_id("Carol Certified"), "");
        assert_eq!(addr_from_user_id("Carol <>"), "");
        assert_eq!(addr_from_user_id(""), "");
    }

    /// The test key is certified by the test certifier and by an unknown key.
    #[test]
    fn test_certifications_of_public_key() {
        let key = carol_public_key();

        // That's why third-party signatures must be split off.
        assert!(key.verify_bindings().is_err());

        let certifications = certifications_of_public_key(&key);
        assert_eq!(certifications.len(), 1);
        let certification = &certifications[0];
        assert_eq!(certification.certifier, CERTIFIER_TEST);
        assert_eq!(certification.fingerprint, CAROL_FINGERPRINT);
        assert_eq!(certification.addr, "carol-certified@example.org");
        assert_eq!(
            certification.user_id,
            "Carol Certified <carol-certified@example.org>"
        );
        assert_eq!(certification.expires, 0);

        let (stripped, third_party) = split_third_party_certifications(key);
        stripped.verify_bindings().unwrap();
        assert_eq!(stripped.details.users.len(), 1);
        assert_eq!(stripped.details.users[0].signatures.len(), 1);
        assert_eq!(third_party.len(), 1);
        assert_eq!(third_party[0].signatures.len(), 2);
        assert!(certifications_of_public_key(&stripped).is_empty());
    }

    /// A certification is bound to the User ID and to the key.
    #[test]
    fn test_certification_is_bound() {
        let key = carol_public_key();

        // Another User ID.
        let mut renamed = key.clone();
        renamed.details.users[0].id = pgp::packet::UserId::from_str(
            pgp::types::PacketHeaderVersion::New,
            "Mallory <carol-certified@example.org>",
        )
        .unwrap();
        assert!(certifications_of_public_key(&renamed).is_empty());

        // Another key.
        let mut other = crate::test_utils::alice_keypair().to_public_key();
        other.details.users = key.details.users.clone();
        assert!(certifications_of_public_key(&other).is_empty());
    }

    #[test]
    fn test_certification_header_value() {
        let value = certification_header_value(&carol_secret_key()).unwrap();
        assert!(value.split(' ').all(|line| line.len() <= 72));
        let key = SignedPublicKey::from_base64(&value).unwrap();
        assert!(key.public_subkeys.is_empty());
        assert_eq!(key.details.users.len(), 1);
        // Self-signature and the certification of the trusted certifier.
        assert_eq!(key.details.users[0].signatures.len(), 2);
        assert_eq!(certifications_of_public_key(&key).len(), 1);

        assert!(certification_header_value(&crate::test_utils::alice_keypair()).is_none());
    }

    /// Tests that the certification is transferred with unencrypted messages
    /// and shown for the address-contact.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certification_of_address_contact() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let carol = carol().await;
        let alice = tcm.alice().await;
        alice.allow_unencrypted().await?;
        let bob = tcm.bob().await;
        bob.allow_unencrypted().await?;

        let self_contact = Contact::get_by_id(&carol, ContactId::SELF).await?;
        assert_eq!(
            self_contact.get_key_certifiers(&carol).await?,
            vec![CERTIFIER_TEST]
        );
        let self_contact = Contact::get_by_id(&alice, ContactId::SELF).await?;
        assert!(self_contact.get_key_certifiers(&alice).await?.is_empty());

        // Before the first message, nothing is known.
        let chat = bob.create_email_chat(&carol).await;
        let contact_id = chat::get_chat_contacts(&bob, chat.id).await?[0];
        let contact = Contact::get_by_id(&bob, contact_id).await?;
        assert!(!contact.is_key_contact());
        assert!(contact.get_key_certifiers(&bob).await?.is_empty());

        for sign_unencrypted in [false, true] {
            carol
                .set_config_bool(crate::config::Config::SignUnencrypted, sign_unencrypted)
                .await?;
            let chat = carol.create_email_chat(&bob).await;
            let sent = carol.send_text(chat.id, "Hi!").await;
            assert_eq!(
                sent.payload().matches("Chat-Key-Certification: ").count(),
                1
            );
            let rcvd = bob.recv_msg(&sent).await;
            assert_eq!(rcvd.text, "Hi!");
            let contact = Contact::get_by_id(&bob, rcvd.from_id).await?;
            assert!(!contact.is_key_contact());
            assert_eq!(
                contact.get_key_certifiers(&bob).await?,
                vec![CERTIFIER_TEST]
            );
        }

        // Uncertified keys do not send the header.
        let chat = alice.create_email_chat(&bob).await;
        let sent = alice.send_text(chat.id, "Hi!").await;
        assert!(!sent.payload().contains("Chat-Key-Certification"));
        let rcvd = bob.recv_msg(&sent).await;
        let contact = Contact::get_by_id(&bob, rcvd.from_id).await?;
        assert!(contact.get_key_certifiers(&bob).await?.is_empty());

        Ok(())
    }

    /// Tests that the certification is transferred with encrypted messages
    /// and shown for the key-contact.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certification_of_key_contact() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let carol = carol().await;
        let bob = tcm.bob().await;

        let chat = carol.create_chat(&bob).await;
        let sent = carol.send_text(chat.id, "Hi!").await;
        // The header is inside the encrypted part.
        assert!(!sent.payload().contains("Chat-Key-Certification"));
        let rcvd = bob.recv_msg(&sent).await;
        assert_eq!(rcvd.text, "Hi!");
        assert!(rcvd.get_showpadlock());

        let contact = Contact::get_by_id(&bob, rcvd.from_id).await?;
        assert!(contact.is_key_contact());
        assert_eq!(contact.fingerprint().unwrap().hex(), CAROL_FINGERPRINT);
        assert_eq!(
            contact.get_key_certifiers(&bob).await?,
            vec![CERTIFIER_TEST]
        );

        // Bob's key is not certified.
        let chat = bob.create_chat(&carol).await;
        let sent = bob.send_text(chat.id, "Hi!").await;
        let rcvd = carol.recv_msg(&sent).await;
        let contact = Contact::get_by_id(&carol, rcvd.from_id).await?;
        assert!(contact.is_key_contact());
        assert!(contact.get_key_certifiers(&carol).await?.is_empty());

        Ok(())
    }

    /// Tests that a key attached by a classic email client is imported
    /// although it has third-party signatures, and that its certification is stored.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certification_from_attached_key() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let bob = tcm.bob().await;
        bob.allow_unencrypted().await?;

        let key = include_str!("../test-data/key/carol-certified-public.asc").replace('\n', "\r\n");
        let raw = format!(
            "From: Carol <carol-certified@example.org>\r\n\
             To: bob@example.net\r\n\
             Subject: My key\r\n\
             Message-ID: <attached-key@example.org>\r\n\
             Date: Sun, 22 Mar 2026 22:37:57 +0000\r\n\
             MIME-Version: 1.0\r\n\
             Content-Type: multipart/mixed; boundary=\"bound\"\r\n\
             \r\n\
             --bound\r\n\
             Content-Type: text/plain; charset=utf-8\r\n\
             \r\n\
             Here is my key.\r\n\
             --bound\r\n\
             Content-Type: application/pgp-keys; name=\"key.asc\"\r\n\
             Content-Disposition: attachment; filename=\"key.asc\"\r\n\
             \r\n\
             {key}\r\n\
             --bound--\r\n"
        );
        let received = receive_imf(&bob, raw.as_bytes(), false).await?.unwrap();
        // The key is not shown as an attachment.
        assert_eq!(received.msg_ids.len(), 1);
        let msg = Message::load_from_db(&bob, received.msg_ids[0]).await?;
        assert_eq!(msg.get_text(), "My key – Here is my key.");

        let contact = Contact::get_by_id(&bob, msg.get_from_id()).await?;
        assert_eq!(
            contact.get_key_certifiers(&bob).await?,
            vec![CERTIFIER_TEST]
        );

        // The key itself is stored without third-party signatures.
        let stored: Vec<u8> = bob
            .sql
            .query_get_value(
                "SELECT public_key FROM public_keys WHERE fingerprint=?",
                (CAROL_FINGERPRINT,),
            )
            .await?
            .unwrap();
        let stored = SignedPublicKey::from_slice(&stored)?;
        stored.verify_bindings()?;

        // Another contact does not get the certification.
        let chat = bob.create_email_chat(&tcm.alice().await).await;
        let contact_id = chat::get_chat_contacts(&bob, chat.id).await?[0];
        let contact = Contact::get_by_id(&bob, contact_id).await?;
        assert!(contact.get_key_certifiers(&bob).await?.is_empty());

        Ok(())
    }
}

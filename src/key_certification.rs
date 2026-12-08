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

use crate::config::Config;
use crate::contact::{Contact, ContactId, Origin};
use crate::context::Context;
use crate::events::EventType;
use crate::headerdef::HeaderDef;
use crate::key::{DcKey, Fingerprint};
use crate::log::warn;
use crate::mimeparser::MimeMessage;
use crate::tools::time;
use deltachat_contact_tools::addr_cmp;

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
///
/// Returns whether a certification was added to the own key.
pub(crate) async fn save_key_certifications(
    context: &Context,
    key: &SignedPublicKey,
) -> Result<bool> {
    let certifications = certifications_of_public_key(key);
    if certifications.is_empty() {
        return Ok(false);
    }
    let self_key_changed = match merge_certifications_into_self_key(context, key).await {
        Ok(changed) => changed,
        Err(err) => {
            warn!(context, "Cannot add certifications to own key: {err:#}.");
            false
        }
    };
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
    Ok(self_key_changed)
}

/// Adds the certifications of the given public key to the own key
/// if it is the own key, as sent back by the certifier after certifying it.
///
/// Only verified signatures of trusted certifiers are added
/// to User IDs the own key already has; nothing else of the own key is changed.
/// Returns whether the own key was changed.
pub(crate) async fn merge_certifications_into_self_key(
    context: &Context,
    key: &SignedPublicKey,
) -> Result<bool> {
    // Serialises changes of the own key and guards the cached public key.
    let mut public_key_cache = context.self_public_key.lock().await;

    // Do not use `load_self_secret_key()` here, it generates a key if there is none.
    let row: Option<(i64, Vec<u8>)> = context
        .sql
        .query_row_optional(
            "SELECT id, private_key
             FROM keypairs
             WHERE id=(SELECT value FROM config WHERE keyname='key_id')",
            (),
            |row| Ok((row.get(0)?, row.get(1)?)),
        )
        .await?;
    let Some((key_id, secret_key_bytes)) = row else {
        return Ok(false);
    };
    let mut secret_key = SignedSecretKey::from_slice(&secret_key_bytes)?;
    if secret_key.primary_key.public_key().fingerprint() != key.primary_key.fingerprint() {
        return Ok(false);
    }

    let mut changed = false;
    for (certification, signature) in verify_certifications(&key.primary_key, &key.details.users) {
        let Some(user) = secret_key
            .details
            .users
            .iter_mut()
            .find(|user| user.id.id() == certification.user_id.as_bytes())
        else {
            continue;
        };
        if !user.signatures.contains(&signature) {
            user.signatures.push(signature);
            changed = true;
        }
    }
    if !changed {
        return Ok(false);
    }

    let public_key = secret_key.to_public_key();
    context
        .sql
        .execute(
            "UPDATE keypairs SET private_key=?, public_key=? WHERE id=?",
            (
                DcKey::to_bytes(&secret_key),
                DcKey::to_bytes(&public_key),
                key_id,
            ),
        )
        .await?;
    *public_key_cache = None;
    drop(public_key_cache);

    info!(context, "Added certifications to own key.");
    context.emit_event(EventType::ContactsChanged(Some(ContactId::SELF)));
    Ok(true)
}

/// How long the own key is valid from the moment it is prepared for certification: 5 years.
const CERTIFIABLE_KEY_VALIDITY_SECS: i64 = 5 * 365 * 24 * 60 * 60 + 24 * 60 * 60;

/// The own key is prepared again if it expires earlier than this, half a year.
const CERTIFIABLE_KEY_MIN_VALIDITY_SECS: i64 = 183 * 24 * 60 * 60;

/// The User ID and the expiration of the own key as prepared for certification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertifiableKey {
    /// The User ID to be certified: `Name <addr>`.
    pub user_id: String,

    /// Timestamp when the key expires.
    pub expires: i64,
}

/// Returns the User ID certifiers shall confirm for the profile:
/// the display name as the user set it and the primary address.
fn certifiable_user_id(name: &str, addr: &str) -> Result<String> {
    // The characters delimiting comment and address must not appear in the name.
    let name: String = name
        .chars()
        .map(|c| {
            if c.is_control() || matches!(c, '<' | '>' | '(' | ')') {
                ' '
            } else {
                c
            }
        })
        .collect();
    let name = name.split_whitespace().collect::<Vec<_>>().join(" ");
    anyhow::ensure!(
        !name.is_empty(),
        "Set your name in the profile first, it becomes part of the key"
    );
    let addr = addr.trim();
    anyhow::ensure!(
        deltachat_contact_tools::may_be_valid_addr(addr),
        "The address of the profile is not valid"
    );
    Ok(format!("{name} <{addr}>"))
}

/// Prepares the own key for being certified by a certifier like Governikus.
///
/// Certifiers confirm that a User ID belongs to an identified person
/// and therefore only certify User IDs containing the name of the person.
/// Keys generated by the core have the User ID `<addr>` and do not expire.
/// This function makes sure the own key has the User ID `Name <addr>`
/// with the display name and the primary address of the profile
/// and expires 5 years from now.
///
/// User IDs that are certified already are kept; other User IDs are removed,
/// so that the exported key shows what is to be certified.
/// The key material is not changed, the key keeps its fingerprint.
/// The key sent to contacts in Autocrypt headers is not affected, it never expires.
pub async fn prepare_self_key_for_certification(context: &Context) -> Result<CertifiableKey> {
    use pgp::crypto::hash::HashAlgorithm;
    use pgp::crypto::sym::SymmetricKeyAlgorithm;
    use pgp::packet::{
        Features, KeyFlags, PacketTrait as _, SignatureConfig, Subpacket, SubpacketData, UserId,
    };
    use pgp::types::{CompressionAlgorithm, Duration, Password, Timestamp};
    use smallvec::smallvec;

    let name = context
        .get_config(crate::config::Config::Displayname)
        .await?
        .unwrap_or_default();
    let addr = context.get_primary_self_addr().await?;
    let user_id = certifiable_user_id(&name, &addr)?;

    crate::key::ensure_secret_key_exists(context).await?;
    let mut public_key_cache = context.self_public_key.lock().await;
    let (key_id, secret_key_bytes): (i64, Vec<u8>) = context
        .sql
        .query_row(
            "SELECT id, private_key
             FROM keypairs
             WHERE id=(SELECT value FROM config WHERE keyname='key_id')",
            (),
            |row| Ok((row.get(0)?, row.get(1)?)),
        )
        .await?;
    let mut secret_key = SignedSecretKey::from_slice(&secret_key_bytes)?;
    let primary_key = secret_key.primary_key.public_key().clone();
    let key_created = i64::from(primary_key.created_at().as_secs());
    let now = time();

    // Returns when the key expires according to the newest valid self-signature of the User ID.
    let expiration = |user: &SignedUser| -> Option<i64> {
        user.signatures
            .iter()
            .filter(|signature| {
                is_issued_by(*signature, &primary_key)
                    && signature.typ() != Some(SignatureType::CertRevocation)
                    && signature
                        .verify_certification(&primary_key, Tag::UserId, &user.id)
                        .is_ok()
            })
            .max_by_key(|signature| signature.created())
            .and_then(|signature| signature.key_expiration_time())
            .filter(|duration| duration.as_secs() > 0)
            .map(|duration| key_created.saturating_add(i64::from(duration.as_secs())))
    };

    let existing = secret_key
        .details
        .users
        .iter()
        .find(|user| user.id.id() == user_id.as_bytes());
    let only_this_user = secret_key.details.users.len() == 1;
    if let Some(expires) = existing.and_then(expiration)
        && only_this_user
        && expires >= now.saturating_add(CERTIFIABLE_KEY_MIN_VALIDITY_SECS)
    {
        return Ok(CertifiableKey { user_id, expires });
    }

    let expires = now.saturating_add(CERTIFIABLE_KEY_VALIDITY_SECS);
    let validity = u32::try_from(expires.saturating_sub(key_created))
        .context("Cannot express the expiration of the key")?;
    let created = Timestamp::from_secs(u32::try_from(now.max(key_created))?);

    let keyflags = {
        let mut keyflags = KeyFlags::default();
        keyflags.set_certify(true);
        keyflags.set_sign(true);
        keyflags
    };
    let features = {
        let mut features = Features::default();
        features.set_seipd_v1(true);
        features.set_seipd_v2(true);
        features
    };
    let mut config = SignatureConfig::from_key(
        rand_old::thread_rng(),
        &secret_key.primary_key,
        SignatureType::CertPositive,
    )?;
    config.hashed_subpackets = vec![
        Subpacket::regular(SubpacketData::SignatureCreationTime(created))?,
        Subpacket::regular(SubpacketData::IssuerFingerprint(secret_key.fingerprint()))?,
        Subpacket::regular(SubpacketData::KeyExpirationTime(Duration::from_secs(
            validity,
        )))?,
        Subpacket::regular(SubpacketData::KeyFlags(keyflags))?,
        Subpacket::regular(SubpacketData::Features(features))?,
        Subpacket::regular(SubpacketData::PreferredSymmetricAlgorithms(smallvec![
            SymmetricKeyAlgorithm::AES256,
            SymmetricKeyAlgorithm::AES192,
            SymmetricKeyAlgorithm::AES128
        ]))?,
        Subpacket::regular(SubpacketData::PreferredHashAlgorithms(smallvec![
            HashAlgorithm::Sha256,
            HashAlgorithm::Sha384,
            HashAlgorithm::Sha512,
            HashAlgorithm::Sha224,
        ]))?,
        Subpacket::regular(SubpacketData::PreferredCompressionAlgorithms(smallvec![
            CompressionAlgorithm::ZLIB,
            CompressionAlgorithm::ZIP,
        ]))?,
        Subpacket::regular(SubpacketData::IsPrimary(true))?,
    ];
    config.unhashed_subpackets = vec![Subpacket::regular(SubpacketData::IssuerKeyId(
        secret_key.legacy_key_id(),
    ))?];
    let user_id_packet = UserId::from_str(pgp::types::PacketHeaderVersion::New, &user_id)?;
    let signature = config.sign_certification(
        &secret_key.primary_key,
        &primary_key,
        &Password::empty(),
        user_id_packet.tag(),
        &user_id_packet,
    )?;
    signature
        .verify_certification(&primary_key, Tag::UserId, &user_id_packet)
        .context("Cannot verify the new self-signature")?;

    // Keep the User ID to certify and those that are certified already.
    let mut users = Vec::new();
    let mut signed_user = SignedUser {
        id: user_id_packet,
        signatures: vec![signature],
    };
    for user in std::mem::take(&mut secret_key.details.users) {
        if user.id.id() == user_id.as_bytes() {
            // Third-party certifications of the User ID stay valid.
            signed_user.signatures.extend(user.signatures);
        } else if !verify_certifications(&primary_key, std::slice::from_ref(&user)).is_empty() {
            users.push(user);
        }
    }
    users.insert(0, signed_user);
    secret_key.details.users = users;

    let public_key = secret_key.to_public_key();
    context
        .sql
        .execute(
            "UPDATE keypairs SET private_key=?, public_key=? WHERE id=?",
            (
                DcKey::to_bytes(&secret_key),
                DcKey::to_bytes(&public_key),
                key_id,
            ),
        )
        .await?;
    *public_key_cache = None;
    drop(public_key_cache);

    info!(context, "Prepared own key for certification.");
    context.emit_event(EventType::ContactsChanged(Some(ContactId::SELF)));
    Ok(CertifiableKey { user_id, expires })
}

/// Maximum size of data searched for certified keys by [`save_certifications_from_data`].
const MAX_SCANNED_LEN: usize = 512 * 1024;

const ARMOR_PUBLIC_KEY: &str = "-----BEGIN PGP PUBLIC KEY BLOCK-----";
const ARMOR_PUBLIC_KEY_END: &str = "-----END PGP PUBLIC KEY BLOCK-----";
const ARMOR_MESSAGE: &str = "-----BEGIN PGP MESSAGE-----";
const ARMOR_MESSAGE_END: &str = "-----END PGP MESSAGE-----";

/// Returns the public keys found in the data:
/// all ASCII-armored blocks or, if there is none, a binary key.
fn public_keys_from_data(data: &[u8]) -> Vec<SignedPublicKey> {
    let mut keys = Vec::new();
    let text = String::from_utf8_lossy(data);
    let mut rest: &str = &text;
    while let Some(start) = rest.find(ARMOR_PUBLIC_KEY) {
        let block = rest.get(start..).unwrap_or_default();
        let Some(end) = block.find(ARMOR_PUBLIC_KEY_END) else {
            break;
        };
        let end = end.saturating_add(ARMOR_PUBLIC_KEY_END.len());
        if let Ok(key) = SignedPublicKey::from_asc(block.get(..end).unwrap_or_default()) {
            keys.push(key);
        }
        rest = block.get(end..).unwrap_or_default();
    }
    if keys.is_empty()
        && !text.contains("-----BEGIN PGP")
        && let Ok(key) = SignedPublicKey::from_slice(data)
    {
        keys.push(key);
    }
    keys
}

/// Decrypts an OpenPGP message that is encrypted to an own key.
///
/// Signatures are not checked: the result is only searched for keys
/// whose certifications are self-authenticating.
async fn decrypt_openpgp_message(context: &Context, data: &[u8]) -> Result<Vec<u8>> {
    use pgp::composed::{DecryptionOptions, Esk, Message, TheRing};

    let secret_keys = crate::key::load_self_secret_keyring(context).await?;
    anyhow::ensure!(!secret_keys.is_empty(), "No own key");
    let data = data.to_vec();
    tokio::task::spawn_blocking(move || -> Result<Vec<u8>> {
        let text = String::from_utf8_lossy(&data);
        let msg = if let Some(start) = text.find(ARMOR_MESSAGE) {
            let block = text.get(start..).unwrap_or_default();
            let end = block
                .find(ARMOR_MESSAGE_END)
                .map(|end| end.saturating_add(ARMOR_MESSAGE_END.len()))
                .context("Unterminated OpenPGP message")?;
            let block = block.get(..end).unwrap_or_default().as_bytes().to_vec();
            Message::from_armor(std::io::Cursor::new(block))?.0
        } else {
            Message::from_bytes(std::io::Cursor::new(data.clone()))?
        };
        let Message::Encrypted { esk, .. } = &msg else {
            anyhow::bail!("Not an encrypted message");
        };
        anyhow::ensure!(
            esk.iter()
                .any(|esk| matches!(esk, Esk::PublicKeyEncryptedSessionKey(_))),
            "Not encrypted to a public key"
        );
        let ring = TheRing {
            secret_keys: secret_keys.iter().collect(),
            decrypt_options: DecryptionOptions::new(),
            ..Default::default()
        };
        let (plain, _ring_result) = msg.decrypt_the_ring(ring, true)?;
        let mut plain = plain.decompress()?;
        Ok(plain.as_data_vec()?)
    })
    .await?
}

/// Searches a text or an attachment of a received message for certified public keys
/// and stores their certifications, see [`save_key_certifications`].
///
/// Finds ASCII-armored and binary public keys, also inside an OpenPGP message
/// that is encrypted to the own key. This is how certifiers like Governikus
/// send back the certified key.
/// Errors are logged only: most data is not a key at all.
///
/// Returns whether a certification was added to the own key.
pub(crate) async fn save_certifications_from_data(context: &Context, data: &[u8]) -> bool {
    if data.is_empty() || data.len() > MAX_SCANNED_LEN {
        return false;
    }
    // Cheap checks first, this is called for every text and attachment:
    // armored data is recognized by its header line,
    // binary data by the first packet (public key, public-key encrypted session key
    // or a marker packet).
    let has_armored_key = memmem(data, ARMOR_PUBLIC_KEY.as_bytes());
    let has_armored_message = memmem(data, ARMOR_MESSAGE.as_bytes());
    let may_be_binary_key = matches!(data.first(), Some(0x98 | 0x99 | 0xc6));
    let may_be_binary_message = matches!(data.first(), Some(0x84 | 0x85 | 0xc1 | 0xca));
    if !(has_armored_key || has_armored_message || may_be_binary_key || may_be_binary_message) {
        return false;
    }

    let mut keys = if has_armored_key || may_be_binary_key {
        public_keys_from_data(data)
    } else {
        Vec::new()
    };
    if keys.is_empty() && (has_armored_message || may_be_binary_message) {
        match decrypt_openpgp_message(context, data).await {
            Ok(plain) if plain.len() <= MAX_SCANNED_LEN => {
                keys = public_keys_from_data(&plain);
            }
            Ok(_) => {}
            Err(err) => {
                info!(
                    context,
                    "Not searching OpenPGP message for certified keys: {err:#}."
                );
            }
        }
    }
    let mut self_key_changed = false;
    for key in keys {
        self_key_changed |= save_key_certifications_or_log(context, &key).await;
    }
    self_key_changed
}

/// Returns whether `needle` occurs in `haystack`.
fn memmem(haystack: &[u8], needle: &[u8]) -> bool {
    haystack
        .windows(needle.len())
        .any(|window| window == needle)
}

/// Stores the certifications from a `Chat-Key-Certification` header.
pub(crate) async fn save_certification_header(context: &Context, value: &str) -> Result<()> {
    anyhow::ensure!(value.len() <= MAX_HEADER_LEN, "Header is too long");
    let key =
        SignedPublicKey::from_base64(value).context("Cannot decode key certification header")?;
    save_key_certifications(context, &key).await?;
    Ok(())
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
    let mut result: Vec<&'static str> = TRUSTED_CERTIFIERS
        .iter()
        .map(|certifier| certifier.id)
        .filter(|id| certifiers.iter().any(|certifier| certifier == id))
        .collect();

    // Keys can also be certified by a passport, see `crate::passport`.
    if crate::passport::get_attestation(context, contact.id)
        .await?
        .is_some()
    {
        result.push(crate::passport::CERTIFIER_PASSPORT);
    }
    Ok(result)
}

/// Returns whether the key is certified by a trusted certifier or by a passport.
pub(crate) async fn is_key_certified(context: &Context, fingerprint: &Fingerprint) -> Result<bool> {
    let fingerprint = fingerprint.hex();
    if context.sql.table_exists("key_certifications").await? {
        let certifiers = context
            .sql
            .query_map_vec(
                "SELECT DISTINCT certifier
                 FROM key_certifications
                 WHERE fingerprint=? AND (expires=0 OR expires>?)",
                (&fingerprint, time()),
                |row| {
                    let certifier: String = row.get(0)?;
                    Ok(certifier)
                },
            )
            .await?;
        // Certifiers that are not trusted any longer do not count.
        if TRUSTED_CERTIFIERS
            .iter()
            .any(|trusted| certifiers.iter().any(|certifier| certifier == trusted.id))
        {
            return Ok(true);
        }
    }
    Ok(
        crate::passport::get_attestation_of_key(context, &fingerprint)
            .await?
            .is_some(),
    )
}

/// Returns the fingerprints of the keys that signed the message validly.
///
/// For encrypted messages, this is the signature the parser found.
/// Unencrypted messages count as signed if they are `multipart/signed` (RFC 3156)
/// and the detached signature is valid for a key that is known:
/// the own key, the key of a trusted certifier,
/// a key the signature names as its issuer or a key of the sender.
/// Keys from the Autocrypt header and attached keys of the message are known
/// as the parser imports them.
async fn valid_signers(
    context: &Context,
    mime_parser: &MimeMessage,
    imf_raw: &[u8],
) -> Result<Vec<Fingerprint>> {
    if let Some((fingerprint, _)) = &mime_parser.signature {
        return Ok(vec![fingerprint.clone()]);
    }
    if mime_parser.was_encrypted() {
        return Ok(Vec::new());
    }
    let Ok(mail) = mailparse::parse_mail(imf_raw) else {
        return Ok(Vec::new());
    };
    if mail.ctype.mimetype != "multipart/signed" {
        return Ok(Vec::new());
    }
    let [_content, signature_part] = &mail.subparts[..] else {
        return Ok(Vec::new());
    };
    let Ok(signature) = signature_part.get_body_raw() else {
        return Ok(Vec::new());
    };

    let mut keyring = crate::key::load_self_public_keyring(context).await?;
    keyring.extend(TRUSTED_CERTIFIERS.iter().map(|certifier| {
        let (key, _third_party) = split_third_party_certifications(certifier.key.clone());
        key
    }));
    let mut key_blobs: Vec<Vec<u8>> = Vec::new();
    for issuer in crate::pgp::detached_signature_issuers(&signature).unwrap_or_default() {
        key_blobs.extend(
            context
                .sql
                .query_map_vec(
                    "SELECT public_key FROM public_keys WHERE fingerprint=?",
                    (issuer.hex(),),
                    |row| {
                        let bytes: Vec<u8> = row.get(0)?;
                        Ok(bytes)
                    },
                )
                .await?,
        );
    }
    // Old signatures name the ID of the key only: try the keys known for the sender.
    key_blobs.extend(
        context
            .sql
            .query_map_vec(
                "SELECT public_key FROM public_keys
                 WHERE fingerprint IN
                 (SELECT fingerprint FROM contacts WHERE addr=? COLLATE NOCASE AND fingerprint!='')",
                (&mime_parser.from.addr,),
                |row| {
                    let bytes: Vec<u8> = row.get(0)?;
                    Ok(bytes)
                },
            )
            .await?,
    );
    for blob in key_blobs {
        if let Ok(key) = SignedPublicKey::from_slice(&blob) {
            keyring.push(key);
        }
    }

    let signers = crate::decrypt::validate_detached_signature(&mail, &keyring)
        .map(|(_content, signers)| signers)
        .unwrap_or_default();
    Ok(signers.into_iter().collect())
}

/// Returns whether the message fetched by the transport has to be dropped
/// because the transport only accepts certified messages
/// and the message is not signed by a certified key.
///
/// Transports are set to accept certified messages only
/// by adding their address to [`Config::CertifiedOnlyTransports`].
/// Such a transport accepts messages with a valid signature
/// of a key that is certified by a trusted certifier or by a passport,
/// so that the user knows who is talking to them.
/// There are exceptions, so that the transport stays usable:
///
/// - Messages signed by the own key are accepted,
///   these are copies of messages sent by other devices of the user.
/// - SecureJoin messages are accepted: the first ones cannot be signed
///   as the keys are not exchanged yet, and they are answered only
///   if the sender knows a secret from an invitation of the user.
/// - Messages of trusted certifiers are accepted: messages signed by their key
///   and messages that add a certification to the own key.
///   The latter is how certifiers send back the certified key;
///   as only a certification the own key does not have yet counts,
///   attaching the public, certified key of the user does not open the transport.
/// - Messages of contacts the user knows already are accepted, see [`is_known_sender`],
///   so that the user can chat with people who do not have a certified key.
pub(crate) async fn is_rejected_by_transport(
    context: &Context,
    transport_id: u32,
    mime_parser: &MimeMessage,
    imf_raw: &[u8],
) -> Result<bool> {
    let Some(certified_only) = context.get_config(Config::CertifiedOnlyTransports).await? else {
        return Ok(false);
    };
    if certified_only.trim().is_empty() {
        return Ok(false);
    }
    let Some(transport_addr) = context
        .sql
        .query_row_optional(
            "SELECT addr FROM transports WHERE id=?",
            (transport_id,),
            |row| {
                let addr: String = row.get(0)?;
                Ok(addr)
            },
        )
        .await?
    else {
        return Ok(false);
    };
    if !certified_only
        .split_whitespace()
        .any(|addr| addr_cmp(addr, &transport_addr))
    {
        return Ok(false);
    }
    if mime_parser.get_header(HeaderDef::SecureJoin).is_some() {
        return Ok(false);
    }

    if mime_parser.certifies_self_key {
        return Ok(false);
    }

    let self_fingerprint = crate::key::self_fingerprint_opt(context).await?;
    for signer in valid_signers(context, mime_parser, imf_raw).await? {
        if self_fingerprint.is_some_and(|fingerprint| fingerprint == signer.hex())
            || TRUSTED_CERTIFIERS
                .iter()
                .any(|certifier| certifier.key.dc_fingerprint() == signer)
            || is_key_certified(context, &signer).await?
        {
            return Ok(false);
        }
    }
    Ok(!is_known_sender(context, mime_parser).await?)
}

/// Returns whether the sender of the message is a contact the user knows already:
///
/// - a contact the user wrote to, created a chat with, added manually
///   or has in the address book,
/// - a contact invited by a QR code or invite link, in either direction,
/// - a member of a chat the user accepted, i.e. that is not a contact request.
///
/// For a message with a valid signature, this is the contact with the key that signed.
/// For other messages, it is the contact with the address of the sender;
/// note that the address of such a message is not authenticated.
/// Blocked contacts are never known senders.
async fn is_known_sender(context: &Context, mime_parser: &MimeMessage) -> Result<bool> {
    let fingerprint = mime_parser
        .signature
        .as_ref()
        .map(|(fingerprint, _)| fingerprint.hex())
        .unwrap_or_default();
    let contacts: Vec<(u32, Origin, bool)> = if fingerprint.is_empty() {
        context
            .sql
            .query_map_vec(
                "SELECT id, origin, blocked FROM contacts
                 WHERE addr=? COLLATE NOCASE AND fingerprint='' AND id>?",
                (&mime_parser.from.addr, ContactId::LAST_SPECIAL),
                |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
            )
            .await?
    } else {
        context
            .sql
            .query_map_vec(
                "SELECT id, origin, blocked FROM contacts WHERE fingerprint=? AND id>?",
                (&fingerprint, ContactId::LAST_SPECIAL),
                |row| Ok((row.get(0)?, row.get(1)?, row.get(2)?)),
            )
            .await?
    };
    for (contact_id, origin, blocked) in contacts {
        if blocked {
            continue;
        }
        if origin >= Origin::CreateChat {
            return Ok(true);
        }
        let accepted_chats = context
            .sql
            .count(
                "SELECT COUNT(*)
                 FROM chats_contacts cc
                 JOIN chats c ON c.id=cc.chat_id
                 WHERE cc.contact_id=?
                   AND cc.add_timestamp >= cc.remove_timestamp
                   AND c.blocked=0
                   AND c.id>?",
                (contact_id, crate::chat::ChatId::LAST_SPECIAL),
            )
            .await?;
        if accepted_chats > 0 {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Imports the certifications of an own or received public key, logging errors only.
///
/// Returns whether a certification was added to the own key.
pub(crate) async fn save_key_certifications_or_log(
    context: &Context,
    key: &SignedPublicKey,
) -> bool {
    match save_key_certifications(context, key).await {
        Ok(self_key_changed) => self_key_changed,
        Err(err) => {
            warn!(context, "Cannot save key certifications: {err:#}.");
            false
        }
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

    /// Receives the message as if the transport of the profile fetched it.
    async fn receive_by_transport(
        context: &TestContext,
        sent: &crate::test_utils::SentMessage<'_>,
    ) -> Result<bool> {
        let transport_id: u32 = context
            .sql
            .query_get_value("SELECT MIN(id) FROM transports", ())
            .await?
            .unwrap();
        receive_raw_by_transport(context, transport_id, sent.payload().as_bytes()).await
    }

    /// Returns whether the transport accepted the message.
    async fn receive_raw_by_transport(
        context: &TestContext,
        transport_id: u32,
        raw: &[u8],
    ) -> Result<bool> {
        let mail = mailparse::parse_mail(raw)?;
        let rfc724_mid = crate::imap::prefetch_get_message_id(&mail.headers).unwrap();
        let received = crate::receive_imf::receive_imf_inner(
            context,
            Some(transport_id),
            &rfc724_mid,
            raw,
            false,
        )
        .await?
        .unwrap();
        Ok(!received.chat_id.is_trash())
    }

    /// Lets the transport of the profile accept certified messages only.
    async fn accept_certified_only(context: &TestContext) -> Result<()> {
        let addr = context.get_primary_self_addr().await?;
        context
            .set_config(Config::CertifiedOnlyTransports, Some(&addr))
            .await?;
        Ok(())
    }

    /// Tests that contacts the user knows already reach a transport
    /// accepting certified messages only, although their keys are not certified.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certified_only_transport_accepts_known_contacts() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = tcm.alice().await;
        alice.allow_unencrypted().await?;
        let fiona = tcm.fiona().await;
        let bob = tcm.bob().await;
        bob.allow_unencrypted().await?;

        // Alice writes unencrypted, she is unknown at first: a contact request.
        let alice_chat = alice.create_email_chat(&bob).await;
        let sent = alice.send_text(alice_chat.id, "request").await;
        let request = bob.recv_msg(&sent).await;
        accept_certified_only(&bob).await?;
        let sent = alice.send_text(alice_chat.id, "unknown 1").await;
        assert!(!receive_by_transport(&bob, &sent).await?);

        // Accepting the chat makes her a known contact.
        request.chat_id.accept(&bob).await?;
        let sent = alice.send_text(alice_chat.id, "known 1").await;
        assert!(receive_by_transport(&bob, &sent).await?);

        // Blocked contacts are not known.
        Contact::block(&bob, request.from_id).await?;
        let sent = alice.send_text(alice_chat.id, "blocked").await;
        assert!(!receive_by_transport(&bob, &sent).await?);

        // Fiona writes encrypted with a key that is not certified.
        let fiona_chat = fiona.create_chat(&bob).await;
        let sent = fiona.send_text(fiona_chat.id, "unknown 2").await;
        assert!(!receive_by_transport(&bob, &sent).await?);

        // Bob creates a chat with her, e.g. after scanning her QR code.
        bob.create_chat(&fiona).await;
        let sent = fiona.send_text(fiona_chat.id, "known 2").await;
        assert!(receive_by_transport(&bob, &sent).await?);

        // A known key-contact does not open the transport
        // for unsigned messages claiming the same address.
        let fiona_email_chat = fiona.create_email_chat(&bob).await;
        fiona.allow_unencrypted().await?;
        let sent = fiona.send_text(fiona_email_chat.id, "unsigned").await;
        assert!(!receive_by_transport(&bob, &sent).await?);

        Ok(())
    }

    /// Tests that the certifier reaches a transport accepting certified messages only
    /// when sending back the certified key, and that the public, certified key
    /// does not open the transport for others.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certified_only_transport_accepts_certifier() -> Result<()> {
        let carol = uncertified_carol().await;
        accept_certified_only(&carol).await?;
        let transport_id: u32 = carol
            .sql
            .query_get_value("SELECT MIN(id) FROM transports", ())
            .await?
            .unwrap();

        // A mail of an unknown sender without anything of value is dropped.
        let raw = mail_from_certifier("text/plain", "Nothing to see here.");
        assert!(!receive_raw_by_transport(&carol, transport_id, raw.as_bytes()).await?);
        assert!(self_certifiers(&carol).await.is_empty());

        // The certifier sends back the certified key.
        let raw = mail_from_certifier(
            "application/pgp-keys",
            include_str!("../test-data/key/carol-certified-public.asc"),
        );
        assert!(receive_raw_by_transport(&carol, transport_id, raw.as_bytes()).await?);
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);

        // Anybody can get the certified key: sending it again does not count.
        let raw = raw.replace("Message-ID: <certified-", "Message-ID: <replayed-");
        assert!(!receive_raw_by_transport(&carol, transport_id, raw.as_bytes()).await?);

        Ok(())
    }

    /// Tests that a transport accepting certified messages only
    /// drops everything that is not signed by a certified key.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certified_only_transport() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let carol = carol().await;
        let alice = tcm.alice().await;
        alice.allow_unencrypted().await?;
        let bob = tcm.bob().await;
        bob.allow_unencrypted().await?;
        let bob_addr = bob.get_primary_self_addr().await?;

        // Without the setting, everything is accepted.
        let alice_email_chat = alice.create_email_chat(&bob).await;
        let sent = alice.send_text(alice_email_chat.id, "unsigned 1").await;
        assert!(receive_by_transport(&bob, &sent).await?);

        // The setting is per transport.
        bob.set_config(Config::CertifiedOnlyTransports, Some("other@example.org"))
            .await?;
        let sent = alice.send_text(alice_email_chat.id, "unsigned 2").await;
        assert!(receive_by_transport(&bob, &sent).await?);

        bob.set_config(
            Config::CertifiedOnlyTransports,
            Some(&format!("other@example.org {}", bob_addr.to_uppercase())),
        )
        .await?;

        // Unsigned messages are dropped, whether the sender has a certified key or not.
        let sent = alice.send_text(alice_email_chat.id, "unsigned 3").await;
        assert!(!receive_by_transport(&bob, &sent).await?);
        let carol_email_chat = carol.create_email_chat(&bob).await;
        let sent = carol.send_text(carol_email_chat.id, "unsigned 4").await;
        assert!(!receive_by_transport(&bob, &sent).await?);
        // Messages not coming from a transport are not affected.
        let sent = carol.send_text(carol_email_chat.id, "unsigned 5").await;
        bob.recv_msg(&sent).await;

        // Signed, unencrypted messages are accepted if the key is certified.
        alice.set_config_bool(Config::SignUnencrypted, true).await?;
        carol.set_config_bool(Config::SignUnencrypted, true).await?;
        let sent = alice.send_text(alice_email_chat.id, "signed 1").await;
        assert!(sent.payload().contains("multipart/signed"));
        assert!(!receive_by_transport(&bob, &sent).await?);
        let sent = carol.send_text(carol_email_chat.id, "signed 2").await;
        assert!(sent.payload().contains("multipart/signed"));
        assert!(receive_by_transport(&bob, &sent).await?);

        // A signature that does not fit the content does not count.
        let mut forged = carol.send_text(carol_email_chat.id, "signed 3").await;
        forged.payload = forged.payload.replace("signed 3", "forged 3");
        assert!(forged.payload().contains("forged 3"));
        assert!(!receive_by_transport(&bob, &forged).await?);

        // The same goes for encrypted messages.
        let chat = alice.create_chat(&bob).await;
        let sent = alice.send_text(chat.id, "encrypted 1").await;
        assert!(!receive_by_transport(&bob, &sent).await?);
        let chat = carol.create_chat(&bob).await;
        let sent = carol.send_text(chat.id, "encrypted 2").await;
        assert!(receive_by_transport(&bob, &sent).await?);

        // Copies of own messages are accepted.
        let bob2 = tcm.bob().await;
        let chat = bob2.create_chat(&alice).await;
        let sent = bob2.send_text(chat.id, "own").await;
        assert!(receive_by_transport(&bob, &sent).await?);

        // Switching the setting off accepts everything again.
        bob.set_config(Config::CertifiedOnlyTransports, None)
            .await?;
        let chat = alice.create_chat(&bob).await;
        let sent = alice.send_text(chat.id, "encrypted 3").await;
        assert!(receive_by_transport(&bob, &sent).await?);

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
    /// Carol with her key as it was before the certifier certified it.
    async fn uncertified_carol() -> TestContext {
        let mut secret_key = carol_secret_key();
        let primary_key = secret_key.primary_key.public_key().clone();
        for user in &mut secret_key.details.users {
            user.signatures
                .retain(|signature| is_issued_by(signature, &primary_key));
        }
        let carol = TestContext::builder()
            .with_key_pair(secret_key)
            .with_address("carol-certified@example.org".to_string())
            .with_id_offset(8000)
            .build(None)
            .await;
        carol.allow_unencrypted().await.unwrap();
        carol
    }

    async fn self_certifiers(context: &TestContext) -> Vec<&'static str> {
        Contact::get_by_id(context, ContactId::SELF)
            .await
            .unwrap()
            .get_key_certifiers(context)
            .await
            .unwrap()
    }

    fn mail_from_certifier(content_type: &str, body: &str) -> String {
        let body = body.replace("\r\n", "\n").replace('\n', "\r\n");
        format!(
            "From: Certifier <certifier@example.com>\r\n\
             To: carol-certified@example.org\r\n\
             Subject: Your certified key\r\n\
             Message-ID: <certified-{}@example.com>\r\n\
             Date: Sun, 22 Mar 2026 22:37:57 +0000\r\n\
             MIME-Version: 1.0\r\n\
             Content-Type: multipart/mixed; boundary=\"bound\"\r\n\
             \r\n\
             --bound\r\n\
             Content-Type: text/plain; charset=utf-8\r\n\
             \r\n\
             Your key is attached.\r\n\
             --bound\r\n\
             Content-Type: {content_type}; name=\"key.asc\"\r\n\
             Content-Disposition: attachment; filename=\"key.asc\"\r\n\
             \r\n\
             {body}\r\n\
             --bound--\r\n",
            body.len()
        )
    }

    /// The certifier sends the certified key back by e-mail:
    /// the certification is added to the own key automatically.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certification_of_own_key_from_attachment() -> Result<()> {
        let carol = uncertified_carol().await;
        assert!(self_certifiers(&carol).await.is_empty());
        let secret_key_before = crate::key::load_self_secret_key(&carol).await?;
        let public_key_before = crate::key::load_self_public_key(&carol).await?;

        let raw = mail_from_certifier(
            "application/pgp-keys",
            include_str!("../test-data/key/carol-certified-public.asc"),
        );
        carol.evtracker.clear_events();
        receive_imf(&carol, raw.as_bytes(), false).await?;
        carol
            .evtracker
            .get_matching(|evt| matches!(evt, EventType::ContactsChanged(Some(ContactId::SELF))))
            .await;

        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);
        let secret_key = crate::key::load_self_secret_key(&carol).await?;
        assert_eq!(secret_key.primary_key, secret_key_before.primary_key);
        assert_eq!(secret_key.secret_subkeys, secret_key_before.secret_subkeys);
        assert_eq!(
            secret_key.details.users.len(),
            secret_key_before.details.users.len()
        );
        assert!(certification_header_value(&secret_key).is_some());
        // The public key used for Autocrypt is still accepted by other clients.
        let public_key = crate::key::load_self_public_key(&carol).await?;
        assert_eq!(
            public_key.dc_fingerprint(),
            public_key_before.dc_fingerprint()
        );
        let (public_key, _third_party) = split_third_party_certifications(public_key);
        public_key.verify_bindings()?;

        // Receiving the key again does not change anything.
        assert!(!merge_certifications_into_self_key(&carol, &carol_public_key()).await?);
        Ok(())
    }

    /// The certified key may also come as an attachment of another type,
    /// inline or encrypted to the own key.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certification_of_own_key_from_other_formats() -> Result<()> {
        let armored = include_str!("../test-data/key/carol-certified-public.asc");

        let carol = uncertified_carol().await;
        let raw = mail_from_certifier("application/octet-stream", armored);
        receive_imf(&carol, raw.as_bytes(), false).await?;
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);

        let carol = uncertified_carol().await;
        let text = format!("Dear Carol,\nthis is your key:\n\n{armored}\nBye");
        save_certifications_from_data(&carol, text.as_bytes()).await;
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);

        let carol = uncertified_carol().await;
        save_certifications_from_data(&carol, &DcKey::to_bytes(&carol_public_key())).await;
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);

        // Encrypted to the own key, as an armored or a binary OpenPGP message.
        let carol = uncertified_carol().await;
        let encrypted = crate::pgp::pk_encrypt(
            armored.as_bytes().to_vec(),
            vec![crate::key::load_self_public_key(&carol).await?],
            None,
            true,
            crate::pgp::SeipdVersion::V1,
        )?;
        let raw = mail_from_certifier("application/octet-stream", &encrypted);
        receive_imf(&carol, raw.as_bytes(), false).await?;
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);

        let carol = uncertified_carol().await;
        let (binary, _headers) = pgp::composed::Message::from_armor(std::io::Cursor::new(
            encrypted.clone().into_bytes(),
        ))?;
        drop(binary);
        let dearmored = {
            let mut dearmor = pgp::armor::Dearmor::new(std::io::Cursor::new(encrypted.as_bytes()));
            let mut bytes = Vec::new();
            std::io::Read::read_to_end(&mut dearmor, &mut bytes)?;
            bytes
        };
        save_certifications_from_data(&carol, &dearmored).await;
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);

        // A message encrypted to someone else is ignored.
        let carol = uncertified_carol().await;
        let alice = TestContext::new_alice().await;
        let encrypted = crate::pgp::pk_encrypt(
            armored.as_bytes().to_vec(),
            vec![crate::key::load_self_public_key(&alice).await?],
            None,
            true,
            crate::pgp::SeipdVersion::V1,
        )?;
        save_certifications_from_data(&carol, encrypted.as_bytes()).await;
        assert!(self_certifiers(&carol).await.is_empty());
        Ok(())
    }

    /// Certifications of other keys and certifications that are not valid
    /// must never end up in the own key.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_own_key_ignores_foreign_certifications() -> Result<()> {
        // The certified key of Carol is not the key of Alice.
        let alice = TestContext::new_alice().await;
        let secret_key_before = DcKey::to_bytes(&crate::key::load_self_secret_key(&alice).await?);
        assert!(!merge_certifications_into_self_key(&alice, &carol_public_key()).await?);
        save_certifications_from_data(
            &alice,
            include_bytes!("../test-data/key/carol-certified-public.asc"),
        )
        .await;
        assert!(self_certifiers(&alice).await.is_empty());
        assert_eq!(
            DcKey::to_bytes(&crate::key::load_self_secret_key(&alice).await?),
            secret_key_before
        );

        // A certification moved to another User ID is not valid.
        let carol = uncertified_carol().await;
        let mut forged = carol_public_key();
        let user = forged.details.users.first_mut().unwrap();
        user.id = pgp::packet::UserId::from_str(
            pgp::types::PacketHeaderVersion::New,
            "Mallory <mallory@example.org>",
        )?;
        assert!(!merge_certifications_into_self_key(&carol, &forged).await?);
        assert!(self_certifiers(&carol).await.is_empty());
        Ok(())
    }
    /// Keys generated by the core get the name of the profile and an expiration
    /// before they are certified.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_prepare_self_key_for_certification() -> Result<()> {
        let alice = TestContext::new_alice().await;
        let fingerprint = crate::key::load_self_public_key(&alice)
            .await?
            .dc_fingerprint();

        // Without a name, there is nothing to certify.
        alice
            .set_config(crate::config::Config::Displayname, None)
            .await?;
        assert!(prepare_self_key_for_certification(&alice).await.is_err());

        alice
            .set_config(
                crate::config::Config::Displayname,
                Some("Alice (A) <Wonder>"),
            )
            .await?;
        let now = time();
        let prepared = prepare_self_key_for_certification(&alice).await?;
        assert_eq!(prepared.user_id, "Alice A Wonder <alice@example.org>");
        let five_years = 5 * 365 * 24 * 60 * 60;
        assert!(prepared.expires >= now + five_years);
        assert!(prepared.expires <= now + five_years + 2 * 24 * 60 * 60);

        let secret_key = crate::key::load_self_secret_key(&alice).await?;
        secret_key.verify_bindings()?;
        assert_eq!(secret_key.dc_fingerprint(), fingerprint);
        assert_eq!(secret_key.details.users.len(), 1);
        let user = &secret_key.details.users[0];
        assert_eq!(user.id.id(), prepared.user_id.as_bytes());
        let created = i64::from(secret_key.primary_key.public_key().created_at().as_secs());
        let duration = user.signatures[0].key_expiration_time().unwrap();
        assert_eq!(created + i64::from(duration.as_secs()), prepared.expires);
        // The subkey used by contacts for encrypting does not expire.
        for subkey in &secret_key.to_public_key().public_subkeys {
            assert!(
                subkey
                    .signatures
                    .iter()
                    .all(|s| s.key_expiration_time().is_none())
            );
        }

        // The exported key is what the certifier gets.
        let exported = SignedPublicKey::from_asc(&secret_key.to_public_key().to_asc())?;
        exported.verify_bindings()?;
        assert_eq!(exported.details.users.len(), 1);

        // Preparing again changes nothing.
        let bytes = DcKey::to_bytes(&secret_key);
        assert_eq!(prepare_self_key_for_certification(&alice).await?, prepared);
        assert_eq!(
            DcKey::to_bytes(&crate::key::load_self_secret_key(&alice).await?),
            bytes
        );

        // The key sent to contacts still works and does not expire.
        let bob = TestContext::new_bob().await;
        let chat = alice.create_chat(&bob).await;
        let sent = alice.send_text(chat.id, "hi").await;
        let msg = bob.recv_msg(&sent).await;
        assert!(msg.get_showpadlock());

        // A changed name leads to a new User ID replacing the uncertified one.
        alice
            .set_config(crate::config::Config::Displayname, Some("Alice Wonder"))
            .await?;
        let prepared = prepare_self_key_for_certification(&alice).await?;
        assert_eq!(prepared.user_id, "Alice Wonder <alice@example.org>");
        let secret_key = crate::key::load_self_secret_key(&alice).await?;
        assert_eq!(secret_key.details.users.len(), 1);
        assert_eq!(secret_key.dc_fingerprint(), fingerprint);
        Ok(())
    }

    /// Certifications are kept when the key is prepared again.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_prepare_certified_key_keeps_certifications() -> Result<()> {
        let carol = carol().await;
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);

        // The same name: the certified User ID gets an expiration.
        carol
            .set_config(crate::config::Config::Displayname, Some("Carol Certified"))
            .await?;
        let prepared = prepare_self_key_for_certification(&carol).await?;
        assert_eq!(
            prepared.user_id,
            "Carol Certified <carol-certified@example.org>"
        );
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);
        let secret_key = crate::key::load_self_secret_key(&carol).await?;
        assert_eq!(secret_key.details.users.len(), 1);

        // Another name: the certified User ID stays next to the new one.
        carol
            .set_config(crate::config::Config::Displayname, Some("Carol Other"))
            .await?;
        let prepared = prepare_self_key_for_certification(&carol).await?;
        assert_eq!(
            prepared.user_id,
            "Carol Other <carol-certified@example.org>"
        );
        assert_eq!(self_certifiers(&carol).await, vec![CERTIFIER_TEST]);
        let secret_key = crate::key::load_self_secret_key(&carol).await?;
        // Without the certifications, which cannot be verified with the key itself,
        // the key is a valid key with both User IDs.
        let (stripped, third_party) = split_third_party_certifications(secret_key.to_public_key());
        stripped.verify_bindings()?;
        assert_eq!(stripped.details.users.len(), 2);
        assert_eq!(third_party.len(), 1);
        assert_eq!(secret_key.details.users.len(), 2);
        assert_eq!(
            secret_key.details.users[0].id.id(),
            prepared.user_id.as_bytes()
        );

        // The certification of the new User ID arrives: both are certified.
        assert!(!merge_certifications_into_self_key(&carol, &carol_public_key()).await?);
        Ok(())
    }
}

//! Certification of OpenPGP keys by electronic passports.
//!
//! An electronic passport (ICAO Doc 9303) contains data groups, e.g. the machine readable zone
//! with the name of the holder (data group 1) and the photo (data group 2),
//! and the document security object: the list of the hashes of the data groups,
//! signed by a document signer of the issuing state, whose certificate is signed
//! by the country signing certification authority (CSCA) of that state.
//!
//! A "passport attestation" binds the name and the issuing state from a passport
//! to the fingerprint of an OpenPGP key, without disclosing the other data of the passport:
//!
//! - It contains the signature of the document signer, the signed attributes
//!   (including the hash of the list of hashes) and the certificate of the document signer.
//!   These are verified as usual up to the certificate of the CSCA,
//!   which must be one of the built-in trusted certificates, see [`masterlist`].
//! - It does neither contain the list of hashes nor data group 1.
//!   Instead, a zero-knowledge proof (a STARK, see the crate `passport_stark`) shows
//!   that the creator of the attestation knows a list with the signed hash
//!   that contains the hash of a data group 1 with the disclosed first line
//!   of the machine readable zone (document type, issuing state and name)
//!   and the disclosed month of expiry.
//! - The proof is bound to the fingerprint of the key and to all other parts of the attestation.
//!
//! Passport number, date of birth, sex, nationality, optional data and the hashes of the photo
//! and the other data groups stay hidden. The signature of the passport is disclosed, however:
//! whoever has read the chip of the same passport can recognise it,
//! and the certificate of the document signer tells roughly when the passport was issued.
//!
//! An attestation proves that its creator had the data of the chip of the passport.
//! It does not prove that the chip was present: who has read a passport once
//! can create attestations for it. Attestations of contacts are therefore accepted
//! only from messages signed with the certified key, so that nobody can attach
//! their name to the key of somebody else.

mod asn1;
mod countries;
mod curves;
mod ec;
mod masterlist;
mod mrz;
mod sod;
mod x509;

use anyhow::{Context as _, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::chat::{self, Chat, ChatId};
use crate::constants::Chattype;
use crate::contact::{Contact, ContactId};
use crate::context::Context;
use crate::events::EventType;
use crate::key::Fingerprint;
use crate::log::warn;
use crate::message::{Message, MsgId, Viewtype};
use crate::param::Param;
use crate::tools::time;

use self::asn1::{TAG_SEQUENCE, single};
use self::sod::SignedData;
use self::x509::{Certificate, Hash, PublicKey, SignatureAlgorithm};

/// ID reported as certifier of keys that are certified by a passport,
/// see [`crate::contact::Contact::get_key_certifiers`].
pub const CERTIFIER_PASSPORT: &str = "passport";

/// The bytes an attestation starts with, including the version of the format.
const MAGIC: &[u8] = b"DCPASSPORT\x01";

/// Name of the file an attestation is sent as.
const FILE_NAME: &str = "passport-attestation.dcpassport";

/// Maximum size of an attestation.
const MAX_LEN: usize = passport_stark::MAX_PROOF_LEN + 64 * 1024;

/// Tolerated difference of clocks.
const CLOCK_SKEW: i64 = 24 * 60 * 60;

/// A passport attestation as it is stored and sent, following [`MAGIC`].
#[derive(Debug, Clone, Serialize, Deserialize)]
struct Attestation {
    /// Fingerprint of the certified OpenPGP key.
    fingerprint: Vec<u8>,

    /// Timestamp of the creation as stated by the creator.
    created: i64,

    /// Certificate of the document signer.
    document_signer: Vec<u8>,

    /// Signed attributes of the document security object as DER-encoded SET.
    signed_attrs: Vec<u8>,

    /// Hash algorithm of the signer, see [`Hash::id`].
    digest_algorithm: u8,

    /// `AlgorithmIdentifier` of the signature.
    signature_algorithm: Vec<u8>,

    /// Signature of the document signer over the signed attributes.
    signature: Vec<u8>,

    /// Length of the hidden list of hashes, the LDS security object.
    lds_len: u32,

    /// Hash algorithm of the data groups.
    lds_hash_algorithm: u8,

    /// Offset of the hash of data group 1 in the LDS security object.
    dg1_hash_offset: u32,

    /// The disclosed characters of the machine readable zone, see [`mrz::disclosed_of_dg1`].
    disclosed: Vec<u8>,

    /// Zero-knowledge proof.
    proof: Vec<u8>,
}

impl Attestation {
    /// Returns what the zero-knowledge proof has to prove.
    fn statement(&self) -> Result<passport_stark::Statement> {
        let digest_algorithm = Hash::from_id(self.digest_algorithm)?;
        let lds_hash_algorithm = Hash::from_id(self.lds_hash_algorithm)?;
        let outer_digest = sod::message_digest(&self.signed_attrs)?.to_vec();
        ensure!(
            outer_digest.len() == digest_algorithm.len(),
            "Message digest has the wrong length"
        );
        ensure!(
            self.disclosed.len() == mrz::DISCLOSED_LEN,
            "Wrong number of disclosed characters"
        );

        // The hash of data group 1 follows the header of its entry in the list.
        let header = sod::data_group_hash_header(1, lds_hash_algorithm.len());
        let header_offset = self
            .dg1_hash_offset
            .checked_sub(header.len() as u32)
            .context("Invalid offset")?;
        let outer_fixed = header
            .into_iter()
            .enumerate()
            .map(|(i, byte)| (header_offset + i as u32, byte))
            .collect();

        let inner_fixed = mrz::DG1_HEADER
            .into_iter()
            .enumerate()
            .map(|(pos, byte)| (pos as u32, byte))
            .chain(
                mrz::disclosed_positions()
                    .zip(&self.disclosed)
                    .map(|(pos, byte)| (pos as u32, *byte)),
            )
            .collect();

        // Bind the proof to the key and to everything else in the attestation.
        let mut bound = self.clone();
        bound.proof = Vec::new();
        let mut context = Sha256::new();
        context.update(MAGIC);
        context.update(postcard::to_allocvec(&bound)?);

        Ok(passport_stark::Statement {
            outer_alg: digest_algorithm.stark_alg()?,
            outer_len: self.lds_len,
            outer_digest,
            outer_fixed,
            inner_alg: lds_hash_algorithm.stark_alg()?,
            inner_len: mrz::DG1_LEN as u32,
            inner_fixed,
            link_offset: self.dg1_hash_offset,
            context: context.finalize().to_vec(),
        })
    }

    fn to_bytes(&self) -> Result<Vec<u8>> {
        let mut bytes = MAGIC.to_vec();
        bytes.extend(postcard::to_allocvec(self)?);
        Ok(bytes)
    }

    fn from_bytes(data: &[u8]) -> Result<Self> {
        ensure!(data.len() <= MAX_LEN, "Attestation is too large");
        let data = data
            .strip_prefix(MAGIC)
            .context("Not a passport attestation of a known version")?;
        let (attestation, rest): (Self, &[u8]) =
            postcard::take_from_bytes(data).context("Cannot parse attestation")?;
        ensure!(rest.is_empty(), "Trailing data after attestation");
        Ok(attestation)
    }
}

/// What a valid passport attestation tells.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PassportAttestation {
    /// Upper-case hex fingerprint of the certified OpenPGP key.
    pub fingerprint: String,

    /// Two-letter code of the country whose CSCA issued the passport, e.g. `DE`.
    pub country: String,

    /// Issuing state as in the machine readable zone of the passport, e.g. `D` or `FRA`.
    pub issuing_state: String,

    /// Surname as in the machine readable zone: upper-case, transliterated.
    pub surname: String,

    /// Given names as in the machine readable zone, possibly truncated.
    pub given_names: String,

    /// Timestamp of the creation as stated by the creator.
    pub created: i64,

    /// Timestamp when the attestation expires:
    /// the end of the month the passport expires in.
    pub expires: i64,
}

/// Returns whether the data looks like a passport attestation.
pub(crate) fn is_attestation(data: &[u8]) -> bool {
    data.starts_with(MAGIC)
}

/// Verifies the document security object: returns the certificate of the document signer
/// that signed it and is certified by a trusted CSCA.
fn verify_document_signer<'a>(
    document_signers: &[&'a [u8]],
    signed_attrs: &[u8],
    algorithm: SignatureAlgorithm,
    signature: &[u8],
) -> Result<Certificate<'a>> {
    let mut error = anyhow::anyhow!("Passport does not contain the certificate of its signer");
    for der in document_signers {
        let result = Certificate::parse(der).and_then(|certificate| {
            PublicKey::from_spki(certificate.spki)?
                .verify(algorithm, signed_attrs, signature)
                .context("Passport is not signed by the included certificate")?;
            Ok(certificate)
        });
        match result {
            Ok(certificate) => {
                masterlist::find_csca(&certificate)?;
                return Ok(certificate);
            }
            Err(err) => error = err,
        }
    }
    Err(error)
}

/// Creates a passport attestation for the OpenPGP key with the given fingerprint.
///
/// `dg1` and `ef_sod` are the files EF.DG1 and EF.SOD as read from the chip of the passport.
/// Creating the proof takes some seconds.
pub fn create_attestation(
    dg1: &[u8],
    ef_sod: &[u8],
    fingerprint: &[u8],
    now: i64,
) -> Result<Vec<u8>> {
    let disclosed = mrz::disclosed_of_dg1(dg1)?;
    let parsed = mrz::parse_disclosed(&disclosed)?;
    ensure!(parsed.expires > now, "Passport is expired");

    let signed_data = SignedData::parse_ef_sod(ef_sod)?;
    let lds = signed_data.content;
    ensure!(
        sod::message_digest(&signed_data.signed_attrs)? == signed_data.digest_algorithm.digest(lds),
        "Document security object is damaged"
    );
    let dg1_hash = sod::find_data_group_hash(lds, 1)?;
    ensure!(
        dg1_hash.hash == dg1_hash.algorithm.digest(dg1),
        "Machine readable zone does not belong to the document security object"
    );
    let document_signer = verify_document_signer(
        &signed_data.certificates,
        &signed_data.signed_attrs,
        signed_data.signature_algorithm()?,
        signed_data.signature,
    )?;

    let mut attestation = Attestation {
        fingerprint: fingerprint.to_vec(),
        created: now,
        document_signer: signed_data
            .certificates
            .iter()
            .find(|der| Certificate::parse(der).is_ok_and(|c| c.tbs == document_signer.tbs))
            .context("Certificate vanished")?
            .to_vec(),
        signed_attrs: signed_data.signed_attrs.clone(),
        digest_algorithm: signed_data.digest_algorithm.id(),
        signature_algorithm: signed_data.signature_algorithm.raw.to_vec(),
        signature: signed_data.signature.to_vec(),
        lds_len: lds.len() as u32,
        lds_hash_algorithm: dg1_hash.algorithm.id(),
        dg1_hash_offset: dg1_hash.offset as u32,
        disclosed,
        proof: Vec::new(),
    };
    let statement = attestation.statement()?;
    attestation.proof = passport_stark::prove(&statement, lds, dg1)?;
    let bytes = attestation.to_bytes()?;
    verify_attestation(&bytes, now).context("Created attestation is not valid")?;
    Ok(bytes)
}

/// Verifies a passport attestation.
///
/// Expired attestations are valid, see [`PassportAttestation::expires`].
pub fn verify_attestation(data: &[u8], now: i64) -> Result<PassportAttestation> {
    let attestation = Attestation::from_bytes(data)?;
    ensure!(
        matches!(attestation.fingerprint.len(), 20 | 32),
        "Invalid fingerprint"
    );
    ensure!(
        attestation.created <= now + CLOCK_SKEW,
        "Attestation is from the future"
    );
    let disclosed = mrz::parse_disclosed(&attestation.disclosed)?;

    // The passport is signed by a document signer of the issuing state.
    let digest_algorithm = Hash::from_id(attestation.digest_algorithm)?;
    let signature_algorithm = SignatureAlgorithm::from_algorithm_identifier(
        &single(&attestation.signature_algorithm, TAG_SEQUENCE)?,
        Some(digest_algorithm),
    )?;
    let document_signer = verify_document_signer(
        &[&attestation.document_signer],
        &attestation.signed_attrs,
        signature_algorithm,
        &attestation.signature,
    )?;
    ensure!(
        document_signer.issuer_country == disclosed.country,
        "Passport of the state {} is signed by the country {}",
        disclosed.issuing_state,
        document_signer.issuer_country
    );
    ensure!(
        document_signer.not_before <= now + CLOCK_SKEW,
        "Certificate of the document signer is not valid yet"
    );

    // The disclosed data is part of what was signed.
    passport_stark::verify(&attestation.statement()?, &attestation.proof)?;

    Ok(PassportAttestation {
        fingerprint: hex::encode_upper(&attestation.fingerprint),
        country: disclosed.country,
        issuing_state: disclosed.issuing_state,
        surname: disclosed.surname,
        given_names: disclosed.given_names,
        created: attestation.created,
        expires: disclosed.expires.min(document_signer.not_after),
    })
}

/// Creates the table for the attestations if needed.
///
/// The table is not created by a migration,
/// so that it does not conflict with migrations added to chatmail core later.
async fn ensure_table(context: &Context) -> Result<()> {
    context
        .sql
        .execute(
            "CREATE TABLE IF NOT EXISTS passport_attestations (
                 fingerprint TEXT PRIMARY KEY NOT NULL, -- Upper-case fingerprint of the certified key.
                 country TEXT NOT NULL, -- Two-letter code of the issuing country.
                 issuing_state TEXT NOT NULL, -- Issuing state as in the passport.
                 surname TEXT NOT NULL,
                 given_names TEXT NOT NULL,
                 created INTEGER NOT NULL, -- Timestamp of the creation.
                 expires INTEGER NOT NULL, -- Timestamp of the expiration.
                 data BLOB NOT NULL -- The attestation.
             ) STRICT",
            (),
        )
        .await?;
    Ok(())
}

/// Verifies the attestation and stores it if it is newer than the stored one.
///
/// `signer` is the fingerprint of the key that signed the message the attestation came with:
/// only the owner of a key may attach a passport to it.
async fn save_attestation(
    context: &Context,
    data: Vec<u8>,
    signer: &str,
) -> Result<PassportAttestation> {
    let now = time();
    let (attestation, data) = tokio::task::spawn_blocking(move || {
        verify_attestation(&data, now).map(|attestation| (attestation, data))
    })
    .await??;
    ensure!(
        attestation.fingerprint == signer,
        "Attestation is for another key than the key of the sender"
    );
    ensure_table(context).await?;
    let rows = context
        .sql
        .execute(
            "INSERT INTO passport_attestations
                 (fingerprint, country, issuing_state, surname, given_names, created, expires, data)
             VALUES (?, ?, ?, ?, ?, ?, ?, ?)
             ON CONFLICT (fingerprint)
             DO UPDATE SET country=excluded.country,
                           issuing_state=excluded.issuing_state,
                           surname=excluded.surname,
                           given_names=excluded.given_names,
                           created=excluded.created,
                           expires=excluded.expires,
                           data=excluded.data
                WHERE excluded.created>created",
            (
                &attestation.fingerprint,
                &attestation.country,
                &attestation.issuing_state,
                &attestation.surname,
                &attestation.given_names,
                attestation.created,
                attestation.expires,
                data,
            ),
        )
        .await?;
    if rows > 0 {
        context.emit_event(EventType::ContactsChanged(None));
    }
    Ok(attestation)
}

/// Stores the passport attestation from an attachment of a received message.
///
/// `signature` is the fingerprint of the key the message is validly signed with.
/// Errors are logged only.
pub(crate) async fn save_attestation_from_attachment(
    context: &Context,
    data: &[u8],
    signature: Option<&Fingerprint>,
) {
    if !is_attestation(data) {
        return;
    }
    let Some(signature) = signature else {
        warn!(
            context,
            "Ignoring passport attestation in unsigned message."
        );
        return;
    };
    match save_attestation(context, data.to_vec(), &signature.hex()).await {
        Ok(attestation) => info!(
            context,
            "Key {} is certified by a passport of {}.",
            attestation.fingerprint,
            attestation.country
        ),
        Err(err) => warn!(context, "Ignoring passport attestation: {err:#}."),
    }
}

/// Certifies the own OpenPGP key by a passport.
///
/// `dg1` and `ef_sod` are the files EF.DG1 and EF.SOD as read from the chip of the passport.
/// They are not stored; the attestation created from them is stored and can be sent to contacts
/// by [`send_self_attestation`]. A previous attestation is replaced.
pub async fn certify_self_key(
    context: &Context,
    dg1: Vec<u8>,
    ef_sod: Vec<u8>,
) -> Result<PassportAttestation> {
    let fingerprint = crate::key::self_fingerprint(context).await?.to_string();
    let fingerprint_bytes = hex::decode(&fingerprint)?;
    let now = time();
    let data = tokio::task::spawn_blocking(move || {
        create_attestation(&dg1, &ef_sod, &fingerprint_bytes, now)
    })
    .await??;

    // Certifying again shall replace the attestation, also within the same second.
    if context.sql.table_exists("passport_attestations").await? {
        context
            .sql
            .execute(
                "DELETE FROM passport_attestations WHERE fingerprint=?",
                (&fingerprint,),
            )
            .await?;
    }
    let attestation = save_attestation(context, data, &fingerprint).await?;
    context.emit_event(EventType::ContactsChanged(Some(ContactId::SELF)));
    Ok(attestation)
}

/// Returns the fingerprint of the key of the contact.
async fn fingerprint_of_contact(
    context: &Context,
    contact_id: ContactId,
) -> Result<Option<String>> {
    if contact_id == ContactId::SELF {
        return Ok(crate::key::self_fingerprint_opt(context)
            .await?
            .map(|fingerprint| fingerprint.to_string()));
    }
    if contact_id.is_special() {
        return Ok(None);
    }
    let contact = Contact::get_by_id(context, contact_id).await?;
    Ok(contact.fingerprint().map(|fingerprint| fingerprint.hex()))
}

/// Returns the passport attestation of the key of the contact
/// if there is one that is not expired.
pub async fn get_attestation(
    context: &Context,
    contact_id: ContactId,
) -> Result<Option<PassportAttestation>> {
    let Some(fingerprint) = fingerprint_of_contact(context, contact_id).await? else {
        return Ok(None);
    };
    get_attestation_of_key(context, &fingerprint).await
}

/// Returns the passport attestation of the key if there is one that is not expired.
pub(crate) async fn get_attestation_of_key(
    context: &Context,
    fingerprint: &str,
) -> Result<Option<PassportAttestation>> {
    if !context.sql.table_exists("passport_attestations").await? {
        return Ok(None);
    }
    context
        .sql
        .query_row_optional(
            "SELECT country, issuing_state, surname, given_names, created, expires
             FROM passport_attestations
             WHERE fingerprint=? AND expires>?",
            (fingerprint, time()),
            |row| {
                Ok(PassportAttestation {
                    fingerprint: fingerprint.to_string(),
                    country: row.get(0)?,
                    issuing_state: row.get(1)?,
                    surname: row.get(2)?,
                    given_names: row.get(3)?,
                    created: row.get(4)?,
                    expires: row.get(5)?,
                })
            },
        )
        .await
}

/// Removes the passport attestation of the own key.
///
/// Contacts who received it keep it.
pub async fn remove_self_attestation(context: &Context) -> Result<()> {
    let Some(fingerprint) = crate::key::self_fingerprint_opt(context).await? else {
        return Ok(());
    };
    if context.sql.table_exists("passport_attestations").await? {
        context
            .sql
            .execute(
                "DELETE FROM passport_attestations WHERE fingerprint=?",
                (fingerprint,),
            )
            .await?;
        context.emit_event(EventType::ContactsChanged(Some(ContactId::SELF)));
    }
    Ok(())
}

/// Sends the passport attestation of the own key to the 1:1 chat as a hidden message.
///
/// The message is sent end-to-end encrypted and signed only;
/// the receiver verifies the attestation and stores it for the key of the sender.
/// Fails if the own key is not certified by a passport.
pub async fn send_self_attestation(context: &Context, chat_id: ChatId) -> Result<MsgId> {
    let chat = Chat::load_from_db(context, chat_id).await?;
    ensure!(
        chat.typ == Chattype::Single && !chat.is_self_talk() && !chat.is_device_talk(),
        "Passport attestations can be sent to 1:1 chats only"
    );
    ensure!(
        chat.is_encrypted(context).await?,
        "Passport attestations can be sent end-to-end encrypted only"
    );
    let fingerprint = crate::key::self_fingerprint(context).await?;
    let data: Option<Vec<u8>> = if context.sql.table_exists("passport_attestations").await? {
        context
            .sql
            .query_row_optional(
                "SELECT data FROM passport_attestations WHERE fingerprint=? AND expires>?",
                (fingerprint, time()),
                |row| row.get(0),
            )
            .await?
    } else {
        None
    };
    let Some(data) = data else {
        bail!("The own key is not certified by a passport");
    };

    let mut msg = Message::new(Viewtype::File);
    msg.set_text(
        "This message certifies my key with my passport. \
         It can be read by apps supporting passport attestations."
            .to_string(),
    );
    msg.set_file_from_bytes(context, FILE_NAME, &data, Some("application/octet-stream"))?;
    msg.hidden = true;
    // Hidden at the receiver as well and never split into two messages,
    // see `crate::payment_info`.
    msg.param.set_int(Param::PaymentInfo, 1);
    chat::send_msg(context, chat_id, &mut msg).await
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::chat::get_chat_msgs;
    use crate::test_utils::TestContextManager;

    const DG1_ECDSA: &[u8] = include_bytes!("../test-data/passport/dg1-ecdsa.bin");
    const SOD_ECDSA: &[u8] = include_bytes!("../test-data/passport/sod-ecdsa.bin");
    const DG1_RSA: &[u8] = include_bytes!("../test-data/passport/dg1-rsa.bin");
    const SOD_RSA: &[u8] = include_bytes!("../test-data/passport/sod-rsa.bin");

    const FINGERPRINT: [u8; 20] = [0xab; 20];

    /// 2026-12-06
    const NOW: i64 = 1796515200;

    #[test]
    fn test_create_and_verify() -> Result<()> {
        for (dg1, sod, surname, given_names) in [
            (DG1_ECDSA, SOD_ECDSA, "ERIKSSON", "ANNA MARIA"),
            (DG1_RSA, SOD_RSA, "MUSTERMANN", "ERIKA"),
        ] {
            let data = create_attestation(dg1, sod, &FINGERPRINT, NOW)?;
            assert!(is_attestation(&data));
            let attestation = verify_attestation(&data, NOW)?;
            assert_eq!(attestation.fingerprint, "AB".repeat(20));
            assert_eq!(attestation.country, "UT");
            assert_eq!(attestation.issuing_state, "UTO");
            assert_eq!(attestation.surname, surname);
            assert_eq!(attestation.given_names, given_names);
            assert_eq!(attestation.created, NOW);
            assert!(attestation.expires > NOW);

            // The attestation does not contain what is hidden:
            // the second line of the machine readable zone and the hashes of the data groups.
            let contains = |needle: &[u8]| data.windows(needle.len()).any(|w| w == needle);
            assert!(contains(&dg1[5..49]));
            assert!(!contains(&dg1[49..58]));
            assert!(!contains(&dg1[58..70]));
            let signed_data = SignedData::parse_ef_sod(sod)?;
            for number in [1, 2, 14] {
                let hash = sod::find_data_group_hash(signed_data.content, number)?;
                assert!(!contains(&hash.hash));
                assert!(!contains(&hash.hash[..8]));
            }
        }
        Ok(())
    }

    #[test]
    fn test_attestation_is_bound() -> Result<()> {
        let data = create_attestation(DG1_ECDSA, SOD_ECDSA, &FINGERPRINT, NOW)?;
        let attestation = Attestation::from_bytes(&data)?;
        let verify = |attestation: &Attestation| verify_attestation(&attestation.to_bytes()?, NOW);
        verify(&attestation)?;

        // Another key.
        let mut other = attestation.clone();
        other.fingerprint = vec![0xcd; 20];
        assert!(verify(&other).is_err());
        // Another name, state or expiry.
        for pos in [2, 5, 20, 44, 47] {
            let mut other = attestation.clone();
            other.disclosed[pos] = if other.disclosed[pos] == b'A' {
                b'B'
            } else {
                b'A'
            };
            if pos >= 44 {
                other.disclosed[pos] = b'1';
            }
            assert!(verify(&other).is_err(), "{pos}");
        }
        // Another time of creation.
        let mut other = attestation.clone();
        other.created -= 1;
        assert!(verify(&other).is_err());
        // The proof of another passport.
        let other_data = create_attestation(DG1_RSA, SOD_RSA, &FINGERPRINT, NOW)?;
        let other_attestation = Attestation::from_bytes(&other_data)?;
        let mut other = attestation.clone();
        other.proof = other_attestation.proof.clone();
        assert!(verify(&other).is_err());
        // The name of another passport.
        let mut other = attestation.clone();
        other.disclosed = other_attestation.disclosed.clone();
        assert!(verify(&other).is_err());
        // A changed signature.
        let mut other = attestation.clone();
        let last = other.signature.len() - 1;
        other.signature[last] ^= 1;
        assert!(verify(&other).is_err());
        // Changed signed attributes.
        let mut other = attestation.clone();
        let last = other.signed_attrs.len() - 1;
        other.signed_attrs[last] ^= 1;
        assert!(verify(&other).is_err());

        // From the future.
        assert!(verify_attestation(&data, NOW - 2 * CLOCK_SKEW).is_err());
        // Damaged data.
        assert!(verify_attestation(&data[..data.len() - 1], NOW).is_err());
        assert!(verify_attestation(&data[1..], NOW).is_err());
        assert!(verify_attestation(MAGIC, NOW).is_err());
        assert!(verify_attestation(b"", NOW).is_err());
        Ok(())
    }

    #[test]
    fn test_wrong_passport_data() -> Result<()> {
        // The machine readable zone of another passport.
        assert!(create_attestation(DG1_RSA, SOD_ECDSA, &FINGERPRINT, NOW).is_err());
        // A changed name.
        let mut dg1 = DG1_ECDSA.to_vec();
        dg1[10] = b'X';
        assert!(create_attestation(&dg1, SOD_ECDSA, &FINGERPRINT, NOW).is_err());
        // A changed security object.
        let mut sod = SOD_ECDSA.to_vec();
        let last = sod.len() - 1;
        sod[last] ^= 1;
        assert!(create_attestation(DG1_ECDSA, &sod, &FINGERPRINT, NOW).is_err());
        assert!(create_attestation(DG1_ECDSA, &SOD_ECDSA[4..], &FINGERPRINT, NOW).is_err());
        // An expired passport.
        let year_2100 = 4102444800;
        assert!(create_attestation(DG1_ECDSA, SOD_ECDSA, &FINGERPRINT, year_2100).is_err());
        Ok(())
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_certify_and_send() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = &tcm.alice().await;
        let bob = &tcm.bob().await;
        let alice_chat = alice.create_chat(bob).await;
        let bob_chat = bob.create_chat(alice).await;
        let bob_msgs = get_chat_msgs(bob, bob_chat.id).await?.len();

        // Without attestation, there is nothing to send.
        assert!(get_attestation(alice, ContactId::SELF).await?.is_none());
        assert!(send_self_attestation(alice, alice_chat.id).await.is_err());
        let self_contact = Contact::get_by_id(alice, ContactId::SELF).await?;
        assert!(self_contact.get_key_certifiers(alice).await?.is_empty());

        let attestation = certify_self_key(alice, DG1_ECDSA.to_vec(), SOD_ECDSA.to_vec()).await?;
        assert_eq!(attestation.surname, "ERIKSSON");
        assert_eq!(
            get_attestation(alice, ContactId::SELF).await?,
            Some(attestation.clone())
        );
        assert_eq!(
            self_contact.get_key_certifiers(alice).await?,
            vec![CERTIFIER_PASSPORT]
        );

        // Bob learns it from the hidden message.
        let alice_contact = bob.add_or_lookup_contact(alice).await;
        assert!(get_attestation(bob, alice_contact.id).await?.is_none());
        send_self_attestation(alice, alice_chat.id).await?;
        let sent = alice.pop_sent_msg().await;
        bob.recv_msg_hidden(&sent).await;
        assert_eq!(get_chat_msgs(bob, bob_chat.id).await?.len(), bob_msgs);
        assert_eq!(
            get_attestation(bob, alice_contact.id).await?,
            Some(attestation.clone())
        );
        let alice_contact = Contact::get_by_id(bob, alice_contact.id).await?;
        assert_eq!(
            alice_contact.get_key_certifiers(bob).await?,
            vec![CERTIFIER_PASSPORT]
        );

        // Certifying again replaces the attestation.
        let attestation2 = certify_self_key(alice, DG1_RSA.to_vec(), SOD_RSA.to_vec()).await?;
        assert_eq!(attestation2.surname, "MUSTERMANN");
        assert_eq!(
            get_attestation(alice, ContactId::SELF).await?,
            Some(attestation2)
        );

        remove_self_attestation(alice).await?;
        assert!(get_attestation(alice, ContactId::SELF).await?.is_none());
        assert!(self_contact.get_key_certifiers(alice).await?.is_empty());
        Ok(())
    }

    /// Nobody can attach their passport to the key of somebody else.
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn test_attestation_for_foreign_key_is_ignored() -> Result<()> {
        let mut tcm = TestContextManager::new();
        let alice = &tcm.alice().await;
        let bob = &tcm.bob().await;
        let fiona = &tcm.fiona().await;
        let fiona_chat = fiona.create_chat(bob).await;
        bob.create_chat(fiona).await;
        let alice_contact = bob.add_or_lookup_contact(alice).await;
        let fiona_contact = bob.add_or_lookup_contact(fiona).await;

        // Fiona creates an attestation for the key of Alice with her own passport
        // and sends it as her attestation.
        let alice_fingerprint = hex::decode(crate::key::self_fingerprint(alice).await?)?;
        let data = create_attestation(DG1_ECDSA, SOD_ECDSA, &alice_fingerprint, time())?;
        ensure_table(fiona).await?;
        fiona
            .sql
            .execute(
                "INSERT INTO passport_attestations
                     (fingerprint, country, issuing_state, surname, given_names, created, expires, data)
                 VALUES (?, 'UT', 'UTO', 'X', 'Y', 0, ?, ?)",
                (
                    crate::key::self_fingerprint(fiona).await?,
                    time() + 1000,
                    data,
                ),
            )
            .await?;
        send_self_attestation(fiona, fiona_chat.id).await?;
        let sent = fiona.pop_sent_msg().await;
        bob.recv_msg_hidden(&sent).await;
        bob.assert_warn("Attestation is for another key than the key of the sender")
            .await;
        assert!(get_attestation(bob, alice_contact.id).await?.is_none());
        assert!(get_attestation(bob, fiona_contact.id).await?.is_none());
        Ok(())
    }
}

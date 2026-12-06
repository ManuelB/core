//! Trusted certificates of the country signing certification authorities (CSCA).
//!
//! Each state issuing electronic passports runs a CSCA whose certificates are the trust anchors
//! for the passports of this state. States exchange them bilaterally and publish
//! the certificates they have validated as "master list".
//! The built-in trust anchors are the certificates of the master list
//! published by the German Federal Office for Information Security (BSI),
//! <https://www.bsi.bund.de/csca>.

use std::sync::LazyLock;

use anyhow::{Context as _, Result, bail, ensure};

use super::asn1::{TAG_INTEGER, TAG_SEQUENCE, TAG_SET, oid, single};
use super::sod::SignedData;
use super::x509::Certificate;

/// German master list issued on 2026-10-01.
///
/// SHA-256 of the file: see the test `test_master_list`.
const MASTER_LIST: &[u8] = include_bytes!("../../assets/csca/DE_ML_2026-10-01-11-50-52.ml");

/// CSCA of Utopia used by the tests.
#[cfg(test)]
const TEST_CSCA: &[&[u8]] = &[
    include_bytes!("../../test-data/passport/csca-ecdsa.der"),
    include_bytes!("../../test-data/passport/csca-rsa.der"),
];

const OID_CSCA_MASTER_LIST: &str = "2.23.136.1.1.2";

/// The certificates of a master list as they are encoded.
fn master_list_certificates(master_list: &'static [u8]) -> Result<Vec<&'static [u8]>> {
    let signed_data = SignedData::parse(master_list)?;
    ensure!(
        signed_data.content_type == oid(OID_CSCA_MASTER_LIST),
        "Not a master list"
    );
    // CscaMasterList ::= SEQUENCE { version INTEGER, certList SET OF Certificate }
    let mut reader = single(signed_data.content, TAG_SEQUENCE)?.reader();
    reader.expect(TAG_INTEGER)?;
    Ok(reader
        .expect(TAG_SET)?
        .reader()
        .read_all()?
        .into_iter()
        .map(|element| element.raw)
        .collect())
}

static TRUST_ANCHORS: LazyLock<Vec<Certificate<'static>>> = LazyLock::new(|| {
    let certificates = master_list_certificates(MASTER_LIST);
    debug_assert!(certificates.is_ok(), "cannot parse master list");
    #[cfg_attr(not(test), allow(unused_mut))]
    let mut certificates = certificates.unwrap_or_default();
    #[cfg(test)]
    certificates.extend(TEST_CSCA);
    certificates
        .into_iter()
        // Certificates that cannot be parsed are of no use.
        .filter_map(|der| Certificate::parse(der).ok())
        .collect()
});

/// Returns the trusted certificate of the CSCA that signed the certificate of a document signer.
pub(crate) fn find_csca(document_signer: &Certificate) -> Result<&'static Certificate<'static>> {
    let mut candidates = TRUST_ANCHORS
        .iter()
        .filter(|anchor| anchor.subject_country == document_signer.issuer_country)
        .peekable();
    if candidates.peek().is_none() {
        bail!(
            "No trusted certificates for the country {}",
            document_signer.issuer_country
        );
    }
    // Names are not always encoded the same way in both certificates
    // and CSCA use several keys: let the signature decide.
    candidates
        .find(|anchor| document_signer.verify_signed_by(anchor.spki).is_ok())
        .with_context(|| {
            format!(
                "Certificate of the document signer is not signed by a trusted certificate of the country {}",
                document_signer.issuer_country
            )
        })
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use sha2::{Digest as _, Sha256};

    use super::*;
    use crate::passport::x509::{PublicKey, SignatureAlgorithm};

    #[test]
    fn test_master_list() -> Result<()> {
        // The file as published by the BSI.
        assert_eq!(
            hex::encode(Sha256::digest(MASTER_LIST)),
            "2bc0f28b35d83f2fc2d1495b1c715add358dfb9ba343e9788bc27a19ced13a9f"
        );
        let certificates = master_list_certificates(MASTER_LIST)?;
        assert_eq!(certificates.len(), 609);

        // All certificates can be parsed and their keys and signature algorithms are supported.
        let mut countries = BTreeSet::new();
        let mut algorithms: BTreeMap<String, usize> = BTreeMap::new();
        let mut self_signed = 0;
        let mut linked = 0;
        let mut unverified = Vec::new();
        for der in &certificates {
            let certificate = Certificate::parse(der)?;
            countries.insert(certificate.subject_country.clone());
            let key = PublicKey::from_spki(certificate.spki)
                .with_context(|| format!("key of {}", certificate.subject_country))?;
            let algorithm = SignatureAlgorithm::from_algorithm_identifier(
                &certificate.signature_algorithm,
                None,
            )?;
            let kind = match &key {
                PublicKey::Rsa(_) => "RSA".to_string(),
                PublicKey::Ec { curve, .. } => curve.name.to_string(),
            };
            *algorithms.entry(kind).or_default() += 1;
            assert!(certificate.not_before < certificate.not_after);

            // Certificates are signed with their own key or, if the CSCA changed its key
            // ("link certificates"), with the key of another certificate of the country.
            if key
                .verify(algorithm, certificate.tbs, certificate.signature)
                .is_ok()
            {
                self_signed += 1;
            } else if find_csca(&certificate).is_ok() {
                linked += 1;
            } else {
                // The previous certificate of the CSCA is not part of the list.
                unverified.push(certificate.subject_country.clone());
            }
        }
        println!(
            "{} countries, {self_signed} self-signed, {linked} linked, unverified: {unverified:?}, keys: {algorithms:?}",
            countries.len()
        );
        assert_eq!(countries.len(), 117);
        assert!(countries.contains("DE"));
        assert!(self_signed > 300);
        assert!(unverified.len() < 20);
        Ok(())
    }

    /// The master list is signed by the German master list signer
    /// whose certificate is signed by the German CSCA, which is in the list.
    #[test]
    fn test_master_list_is_signed_by_german_csca() -> Result<()> {
        let signed_data = SignedData::parse(MASTER_LIST)?;
        let signer = signed_data
            .certificates
            .iter()
            .filter_map(|der| Certificate::parse(der).ok())
            .find(|certificate| {
                PublicKey::from_spki(certificate.spki)
                    .and_then(|key| {
                        key.verify(
                            signed_data.signature_algorithm()?,
                            &signed_data.signed_attrs,
                            signed_data.signature,
                        )
                    })
                    .is_ok()
            })
            .context("master list is not signed by an included certificate")?;
        assert_eq!(signer.subject_country, "DE");
        let digest = crate::passport::sod::message_digest(&signed_data.signed_attrs)?;
        assert_eq!(
            digest,
            signed_data.digest_algorithm.digest(signed_data.content)
        );
        let csca = find_csca(&signer)?;
        assert_eq!(csca.subject_country, "DE");
        Ok(())
    }
}

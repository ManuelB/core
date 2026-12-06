//! The document security object (EF.SOD) of an electronic passport, ICAO Doc 9303 part 10.
//!
//! The security object is CMS signed data. Its content, the "LDS security object",
//! lists the hashes of the data groups of the passport.
//! It is signed by the document signer whose certificate is usually included
//! and which is in turn signed by the country signing certification authority (CSCA).

use anyhow::{Context as _, Result, bail, ensure};

use super::asn1::{
    Reader, TAG_INTEGER, TAG_OCTET_STRING, TAG_OID, TAG_SEQUENCE, TAG_SET, Tlv, context,
    encode_len, oid, single,
};
use super::x509::{Hash, SignatureAlgorithm};

const OID_SIGNED_DATA: &str = "1.2.840.113549.1.7.2";
const OID_MESSAGE_DIGEST: &str = "1.2.840.113549.1.9.4";

/// Tag of the file EF.SOD.
const TAG_EF_SOD: u8 = 0x77;

/// Parts of CMS signed data.
#[derive(Debug, Clone)]
pub(crate) struct SignedData<'a> {
    /// Object identifier of the type of the content.
    pub content_type: &'a [u8],

    /// The signed content.
    pub content: &'a [u8],

    /// The included certificates as they are encoded.
    pub certificates: Vec<&'a [u8]>,

    /// Hash algorithm of the signer.
    pub digest_algorithm: Hash,

    /// The signed attributes as they are signed: a DER-encoded SET.
    pub signed_attrs: Vec<u8>,

    /// `AlgorithmIdentifier` of the signature.
    pub signature_algorithm: Tlv<'a>,
    pub signature: &'a [u8],
}

impl<'a> SignedData<'a> {
    /// Parses a `ContentInfo` containing signed data with one signer.
    pub fn parse(der: &'a [u8]) -> Result<Self> {
        let mut reader = single(der, TAG_SEQUENCE)?.reader();
        ensure!(
            reader.expect(TAG_OID)?.value == oid(OID_SIGNED_DATA),
            "Not signed data"
        );
        let mut reader = reader
            .expect(context(0))?
            .reader()
            .expect(TAG_SEQUENCE)?
            .reader();
        reader.expect(TAG_INTEGER)?; // version
        reader.expect(TAG_SET)?; // digest algorithms

        let mut content_info = reader.expect(TAG_SEQUENCE)?.reader();
        let content_type = content_info.expect(TAG_OID)?.value;
        let content = content_info
            .expect(context(0))
            .context("Signed data without content")?
            .reader()
            .expect(TAG_OCTET_STRING)?
            .value;

        let certificates = match reader.optional(context(0))? {
            Some(certificates) => certificates
                .reader()
                .read_all()?
                .into_iter()
                .filter(|element| element.tag == TAG_SEQUENCE)
                .map(|element| element.raw)
                .collect(),
            None => Vec::new(),
        };
        reader.optional(context(1))?; // revocation lists

        let mut signer_infos = reader.expect(TAG_SET)?.reader();
        let mut signer = signer_infos.expect(TAG_SEQUENCE)?.reader();
        ensure!(signer_infos.is_empty(), "More than one signer");
        signer.expect(TAG_INTEGER)?; // version
        signer.read()?; // signer identifier
        let digest_algorithm = Hash::from_algorithm_identifier(&signer.expect(TAG_SEQUENCE)?)?;
        let attrs = signer
            .optional(context(0))?
            .context("Signature without signed attributes")?;
        let signature_algorithm = signer.expect(TAG_SEQUENCE)?;
        let signature = signer.expect(TAG_OCTET_STRING)?.value;

        // The attributes are signed as a SET, but stored with an implicit tag.
        let mut signed_attrs = vec![TAG_SET];
        signed_attrs.extend(encode_len(attrs.value.len()));
        signed_attrs.extend_from_slice(attrs.value);

        Ok(Self {
            content_type,
            content,
            certificates,
            digest_algorithm,
            signed_attrs,
            signature_algorithm,
            signature,
        })
    }

    /// Parses the file EF.SOD of a passport.
    pub fn parse_ef_sod(ef_sod: &'a [u8]) -> Result<Self> {
        let mut reader = Reader::new(ef_sod);
        let file = reader
            .expect(TAG_EF_SOD)
            .context("Not a document security object")?;
        // Files read from the chip may be followed by padding.
        Self::parse(file.value)
    }

    /// The signature algorithm of the signer.
    pub fn signature_algorithm(&self) -> Result<SignatureAlgorithm> {
        SignatureAlgorithm::from_algorithm_identifier(
            &self.signature_algorithm,
            Some(self.digest_algorithm),
        )
    }
}

/// Returns the attribute `messageDigest` of signed attributes given as DER-encoded SET:
/// the hash of the signed content.
pub(crate) fn message_digest(signed_attrs: &[u8]) -> Result<&[u8]> {
    // SET OF SEQUENCE { type OID, values SET OF ANY }
    let mut reader = single(signed_attrs, TAG_SET)?.reader();
    let mut digest = None;
    while !reader.is_empty() {
        let mut attribute = reader.expect(TAG_SEQUENCE)?.reader();
        if attribute.expect(TAG_OID)?.value == oid(OID_MESSAGE_DIGEST) {
            ensure!(digest.is_none(), "More than one message digest");
            let mut values = attribute.expect(TAG_SET)?.reader();
            digest = Some(values.expect(TAG_OCTET_STRING)?.value);
            ensure!(values.is_empty(), "More than one message digest");
        }
    }
    digest.context("Signed attributes without message digest")
}

/// The hash of a data group in the LDS security object.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct DataGroupHash {
    /// Hash algorithm of the data groups.
    pub algorithm: Hash,

    /// Offset of the hash in the security object.
    pub offset: usize,

    /// The hash.
    pub hash: Vec<u8>,
}

/// Returns the bytes in front of the hash of data group `number` in the LDS security object
/// for a hash of `hash_len` bytes: the header of the entry `DataGroupHash`.
///
/// `SEQUENCE { dataGroupNumber INTEGER, dataGroupHashValue OCTET STRING }`
pub(crate) fn data_group_hash_header(number: u8, hash_len: usize) -> Vec<u8> {
    debug_assert!(hash_len < 0x7b);
    vec![
        TAG_SEQUENCE,
        (hash_len + 5) as u8,
        TAG_INTEGER,
        1,
        number,
        TAG_OCTET_STRING,
        hash_len as u8,
    ]
}

/// Finds the hash of data group `number` in the LDS security object.
pub(crate) fn find_data_group_hash(
    lds_security_object: &[u8],
    number: u8,
) -> Result<DataGroupHash> {
    // LDSSecurityObject ::= SEQUENCE { version INTEGER, hashAlgorithm AlgorithmIdentifier,
    //   dataGroupHashValues SEQUENCE OF DataGroupHash, ... }
    let mut reader = single(lds_security_object, TAG_SEQUENCE)
        .context("Invalid LDS security object")?
        .reader();
    reader.expect(TAG_INTEGER)?;
    let algorithm = Hash::from_algorithm_identifier(&reader.expect(TAG_SEQUENCE)?)?;
    let mut hashes = reader.expect(TAG_SEQUENCE)?.reader();
    while !hashes.is_empty() {
        let entry = hashes.expect(TAG_SEQUENCE)?;
        let mut entry_reader = entry.reader();
        if entry_reader.expect(TAG_INTEGER)?.small_uint()? != u32::from(number) {
            continue;
        }
        let hash = entry_reader.expect(TAG_OCTET_STRING)?.value;
        ensure!(hash.len() == algorithm.len(), "Hash has the wrong length");
        // The proof discloses the header of the entry, it must be encoded as expected.
        let header = data_group_hash_header(number, hash.len());
        ensure!(
            entry.raw.len() == header.len() + hash.len() && entry.raw.starts_with(&header),
            "Unusual encoding of the LDS security object"
        );
        // `hash` is a part of `lds_security_object`.
        let offset = hash.as_ptr() as usize - lds_security_object.as_ptr() as usize;
        ensure!(
            lds_security_object.get(offset..offset + hash.len()) == Some(hash),
            "Cannot locate hash"
        );
        return Ok(DataGroupHash {
            algorithm,
            offset,
            hash: hash.to_vec(),
        });
    }
    bail!("LDS security object has no hash of data group {number}");
}

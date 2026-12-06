//! X.509 certificates and signatures as used by electronic passports.

use anyhow::{Context as _, Result, bail, ensure};
use chrono::NaiveDate;
use rsa::{BigUint, Pkcs1v15Sign, Pss, RsaPublicKey};
use sha2::Digest as _;

use super::asn1::{
    TAG_BIT_STRING, TAG_GENERALIZED_TIME, TAG_INTEGER, TAG_OCTET_STRING, TAG_OID, TAG_SEQUENCE,
    TAG_SET, TAG_UTC_TIME, Tlv, context, oid, single,
};
use super::ec::Curve;

/// Maximum size of an RSA modulus in bits.
const MAX_RSA_BITS: usize = 8192;

/// A hash algorithm.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Hash {
    Sha1,
    Sha224,
    Sha256,
    Sha384,
    Sha512,
}

impl Hash {
    const ALL: [Hash; 5] = [
        Hash::Sha1,
        Hash::Sha224,
        Hash::Sha256,
        Hash::Sha384,
        Hash::Sha512,
    ];

    /// Object identifier of the algorithm.
    fn oid(self) -> Vec<u8> {
        oid(match self {
            Self::Sha1 => "1.3.14.3.2.26",
            Self::Sha224 => "2.16.840.1.101.3.4.2.4",
            Self::Sha256 => "2.16.840.1.101.3.4.2.1",
            Self::Sha384 => "2.16.840.1.101.3.4.2.2",
            Self::Sha512 => "2.16.840.1.101.3.4.2.3",
        })
    }

    pub fn from_oid(value: &[u8]) -> Result<Self> {
        Self::ALL
            .into_iter()
            .find(|hash| hash.oid() == value)
            .ok_or_else(|| anyhow::anyhow!("Unknown hash algorithm {}", hex::encode(value)))
    }

    /// Reads an `AlgorithmIdentifier` of a hash algorithm.
    pub fn from_algorithm_identifier(algorithm: &Tlv) -> Result<Self> {
        ensure!(
            algorithm.tag == TAG_SEQUENCE,
            "Expected AlgorithmIdentifier"
        );
        Self::from_oid(algorithm.reader().expect(TAG_OID)?.value)
    }

    pub fn digest(self, data: &[u8]) -> Vec<u8> {
        match self {
            Self::Sha1 => sha1::Sha1::digest(data).to_vec(),
            Self::Sha224 => sha2::Sha224::digest(data).to_vec(),
            Self::Sha256 => sha2::Sha256::digest(data).to_vec(),
            Self::Sha384 => sha2::Sha384::digest(data).to_vec(),
            Self::Sha512 => sha2::Sha512::digest(data).to_vec(),
        }
    }

    pub fn len(self) -> usize {
        match self {
            Self::Sha1 => 20,
            Self::Sha224 => 28,
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }

    /// Stable ID used in attestations.
    pub fn id(self) -> u8 {
        match self {
            Self::Sha1 => 0,
            Self::Sha224 => 1,
            Self::Sha256 => 2,
            Self::Sha384 => 3,
            Self::Sha512 => 4,
        }
    }

    pub fn from_id(id: u8) -> Result<Self> {
        Self::ALL
            .into_iter()
            .find(|hash| hash.id() == id)
            .ok_or_else(|| anyhow::anyhow!("Unknown hash algorithm {id}"))
    }

    /// The algorithm as supported by the proof system; SHA-1 is not supported.
    pub fn stark_alg(self) -> Result<passport_stark::HashAlg> {
        Ok(match self {
            Self::Sha1 => bail!("Passports using SHA-1 are not supported"),
            Self::Sha224 => passport_stark::HashAlg::Sha224,
            Self::Sha256 => passport_stark::HashAlg::Sha256,
            Self::Sha384 => passport_stark::HashAlg::Sha384,
            Self::Sha512 => passport_stark::HashAlg::Sha512,
        })
    }

    /// The `DigestInfo` a hash is prefixed with in RSA signatures according to PKCS #1 v1.5.
    fn digest_info_prefix(self) -> Vec<u8> {
        let oid = self.oid();
        let len = self.len();
        // SEQUENCE { SEQUENCE { OID, NULL }, OCTET STRING }
        let mut prefix = vec![
            TAG_SEQUENCE,
            (oid.len() + len + 8) as u8,
            TAG_SEQUENCE,
            (oid.len() + 4) as u8,
            TAG_OID,
            oid.len() as u8,
        ];
        prefix.extend(oid);
        prefix.extend([0x05, 0x00, TAG_OCTET_STRING, len as u8]);
        prefix
    }
}

/// A signature algorithm.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SignatureAlgorithm {
    /// RSASSA-PKCS1-v1_5.
    RsaPkcs1(Hash),

    /// RSASSA-PSS with MGF1 using the same hash.
    RsaPss { hash: Hash, salt_len: usize },

    /// ECDSA; `plain` if the signature is `r || s` instead of a DER sequence.
    Ecdsa { hash: Hash, plain: bool },
}

impl SignatureAlgorithm {
    /// Reads an `AlgorithmIdentifier` of a signature algorithm.
    ///
    /// `default_hash` is the hash algorithm used if the identifier names the kind of key only,
    /// as it is common in the signer info of signed data.
    pub fn from_algorithm_identifier(algorithm: &Tlv, default_hash: Option<Hash>) -> Result<Self> {
        ensure!(
            algorithm.tag == TAG_SEQUENCE,
            "Expected AlgorithmIdentifier"
        );
        let mut reader = algorithm.reader();
        let id = reader.expect(TAG_OID)?.value;
        let default_hash =
            || default_hash.ok_or_else(|| anyhow::anyhow!("Signature algorithm without hash"));

        let rsa = [
            ("1.2.840.113549.1.1.5", Hash::Sha1),
            ("1.2.840.113549.1.1.14", Hash::Sha224),
            ("1.2.840.113549.1.1.11", Hash::Sha256),
            ("1.2.840.113549.1.1.12", Hash::Sha384),
            ("1.2.840.113549.1.1.13", Hash::Sha512),
        ];
        let ecdsa = [
            ("1.2.840.10045.4.1", Hash::Sha1, false),
            ("1.2.840.10045.4.3.1", Hash::Sha224, false),
            ("1.2.840.10045.4.3.2", Hash::Sha256, false),
            ("1.2.840.10045.4.3.3", Hash::Sha384, false),
            ("1.2.840.10045.4.3.4", Hash::Sha512, false),
            // BSI TR-03111
            ("0.4.0.127.0.7.1.1.4.1.1", Hash::Sha1, true),
            ("0.4.0.127.0.7.1.1.4.1.2", Hash::Sha224, true),
            ("0.4.0.127.0.7.1.1.4.1.3", Hash::Sha256, true),
            ("0.4.0.127.0.7.1.1.4.1.4", Hash::Sha384, true),
            ("0.4.0.127.0.7.1.1.4.1.5", Hash::Sha512, true),
        ];
        if let Some((_, hash)) = rsa.iter().find(|(dotted, _)| oid(dotted) == id) {
            return Ok(Self::RsaPkcs1(*hash));
        }
        if let Some((_, hash, plain)) = ecdsa.iter().find(|(dotted, _, _)| oid(dotted) == id) {
            return Ok(Self::Ecdsa {
                hash: *hash,
                plain: *plain,
            });
        }
        if id == oid(OID_RSA_ENCRYPTION) {
            return Ok(Self::RsaPkcs1(default_hash()?));
        }
        if id == oid(OID_EC_PUBLIC_KEY) {
            return Ok(Self::Ecdsa {
                hash: default_hash()?,
                plain: false,
            });
        }
        if id == oid(OID_RSASSA_PSS) {
            // RSASSA-PSS-params ::= SEQUENCE {
            //   hashAlgorithm [0] DEFAULT sha1, maskGenAlgorithm [1] DEFAULT mgf1SHA1,
            //   saltLength [2] DEFAULT 20, trailerField [3] DEFAULT 1 }
            let mut hash = Hash::Sha1;
            let mut mgf_hash = Hash::Sha1;
            let mut salt_len = 20;
            if let Some(params) = reader.optional(TAG_SEQUENCE)? {
                let mut params = params.reader();
                if let Some(element) = params.optional(context(0))? {
                    hash = Hash::from_algorithm_identifier(&element.reader().read()?)?;
                }
                if let Some(element) = params.optional(context(1))? {
                    let mgf = element.reader().expect(TAG_SEQUENCE)?;
                    let mut mgf = mgf.reader();
                    ensure!(
                        mgf.expect(TAG_OID)?.value == oid("1.2.840.113549.1.1.8"),
                        "Unknown mask generation function"
                    );
                    mgf_hash = Hash::from_algorithm_identifier(&mgf.read()?)?;
                }
                if let Some(element) = params.optional(context(2))? {
                    salt_len = element.reader().expect(TAG_INTEGER)?.small_uint()? as usize;
                }
                if let Some(element) = params.optional(context(3))? {
                    ensure!(
                        element.reader().expect(TAG_INTEGER)?.small_uint()? == 1,
                        "Unknown trailer field"
                    );
                }
            }
            ensure!(
                hash == mgf_hash,
                "RSASSA-PSS with different hash algorithms is not supported"
            );
            ensure!(salt_len <= 512, "Invalid salt length");
            return Ok(Self::RsaPss { hash, salt_len });
        }
        bail!("Unknown signature algorithm {}", hex::encode(id));
    }

    /// The hash algorithm the signed data is hashed with.
    pub fn hash(self) -> Hash {
        match self {
            Self::RsaPkcs1(hash) | Self::RsaPss { hash, .. } | Self::Ecdsa { hash, .. } => hash,
        }
    }
}

const OID_RSA_ENCRYPTION: &str = "1.2.840.113549.1.1.1";
const OID_RSASSA_PSS: &str = "1.2.840.113549.1.1.10";
const OID_EC_PUBLIC_KEY: &str = "1.2.840.10045.2.1";
const OID_PRIME_FIELD: &str = "1.2.840.10045.1.1";
const OID_COUNTRY_NAME: &str = "2.5.4.6";

/// A public key.
#[derive(Debug)]
pub(crate) enum PublicKey {
    Rsa(RsaPublicKey),
    Ec {
        curve: &'static Curve,

        /// Uncompressed point.
        point: Vec<u8>,
    },
}

impl PublicKey {
    /// Reads a `SubjectPublicKeyInfo`.
    pub fn from_spki(spki: &[u8]) -> Result<Self> {
        let mut reader = single(spki, TAG_SEQUENCE)?.reader();
        let algorithm = reader.expect(TAG_SEQUENCE)?;
        let key = reader.expect(TAG_BIT_STRING)?.bit_string()?;
        let mut algorithm = algorithm.reader();
        let id = algorithm.expect(TAG_OID)?.value;

        if id == oid(OID_RSA_ENCRYPTION) || id == oid(OID_RSASSA_PSS) {
            let mut key = single(key, TAG_SEQUENCE)?.reader();
            let n = BigUint::from_bytes_be(key.expect(TAG_INTEGER)?.uint()?);
            let e = BigUint::from_bytes_be(key.expect(TAG_INTEGER)?.uint()?);
            ensure!(n.bits() >= 1024, "RSA key is too short");
            let key =
                RsaPublicKey::new_with_max_size(n, e, MAX_RSA_BITS).context("Invalid RSA key")?;
            return Ok(Self::Rsa(key));
        }
        if id == oid(OID_EC_PUBLIC_KEY) {
            let params = algorithm.read()?;
            let curve = match params.tag {
                TAG_OID => Curve::by_oid(params.value)?,
                TAG_SEQUENCE => explicit_curve(&params)?,
                _ => bail!("Unknown elliptic curve parameters"),
            };
            ensure!(
                key.len() == 1 + 2 * curve.coordinate_len() && key.first() == Some(&4),
                "Public key is not an uncompressed point"
            );
            return Ok(Self::Ec {
                curve,
                point: key.to_vec(),
            });
        }
        bail!("Unknown kind of public key {}", hex::encode(id));
    }

    /// Verifies the signature of `message`.
    pub fn verify(
        &self,
        algorithm: SignatureAlgorithm,
        message: &[u8],
        signature: &[u8],
    ) -> Result<()> {
        let digest = algorithm.hash().digest(message);
        match (self, algorithm) {
            (Self::Rsa(key), SignatureAlgorithm::RsaPkcs1(hash)) => {
                let scheme = Pkcs1v15Sign {
                    hash_len: Some(hash.len()),
                    prefix: hash.digest_info_prefix().into_boxed_slice(),
                };
                key.verify(scheme, &digest, signature)
                    .context("RSA signature is not valid")
            }
            (Self::Rsa(key), SignatureAlgorithm::RsaPss { hash, salt_len }) => {
                let scheme = match hash {
                    Hash::Sha1 => Pss::new_with_salt::<sha1::Sha1>(salt_len),
                    Hash::Sha224 => Pss::new_with_salt::<sha2::Sha224>(salt_len),
                    Hash::Sha256 => Pss::new_with_salt::<sha2::Sha256>(salt_len),
                    Hash::Sha384 => Pss::new_with_salt::<sha2::Sha384>(salt_len),
                    Hash::Sha512 => Pss::new_with_salt::<sha2::Sha512>(salt_len),
                };
                key.verify(scheme, &digest, signature)
                    .context("RSA-PSS signature is not valid")
            }
            (Self::Ec { curve, point }, SignatureAlgorithm::Ecdsa { plain, .. }) => {
                if plain {
                    ensure!(
                        signature.len().is_multiple_of(2) && !signature.is_empty(),
                        "Invalid ECDSA signature"
                    );
                    let (r, s) = signature.split_at(signature.len() / 2);
                    curve.verify(point, &digest, r, s)
                } else {
                    let mut reader = single(signature, TAG_SEQUENCE)
                        .context("Invalid ECDSA signature")?
                        .reader();
                    let r = reader.expect(TAG_INTEGER)?.uint()?;
                    let s = reader.expect(TAG_INTEGER)?.uint()?;
                    ensure!(reader.is_empty(), "Invalid ECDSA signature");
                    curve.verify(point, &digest, r, s)
                }
            }
            _ => bail!("Signature algorithm does not fit to the key"),
        }
    }
}

/// Returns the known curve with the given explicit parameters.
fn explicit_curve(params: &Tlv) -> Result<&'static Curve> {
    // ECParameters ::= SEQUENCE { version, fieldID SEQUENCE { fieldType, prime },
    //   curve SEQUENCE { a, b, seed OPTIONAL }, base, order, cofactor OPTIONAL }
    let mut reader = params.reader();
    reader.expect(TAG_INTEGER)?;
    let mut field = reader.expect(TAG_SEQUENCE)?.reader();
    ensure!(
        field.expect(TAG_OID)?.value == oid(OID_PRIME_FIELD),
        "Elliptic curve is not defined over a prime field"
    );
    let p = BigUint::from_bytes_be(field.expect(TAG_INTEGER)?.uint()?);
    let mut curve = reader.expect(TAG_SEQUENCE)?.reader();
    let a = BigUint::from_bytes_be(curve.expect(TAG_OCTET_STRING)?.value);
    let b = BigUint::from_bytes_be(curve.expect(TAG_OCTET_STRING)?.value);
    let base = reader.expect(TAG_OCTET_STRING)?.value;
    let n = BigUint::from_bytes_be(reader.expect(TAG_INTEGER)?.uint()?);
    let base = if let Some((4, coordinates)) = base.split_first()
        && coordinates.len().is_multiple_of(2)
    {
        let (x, y) = coordinates.split_at(coordinates.len() / 2);
        Some((BigUint::from_bytes_be(x), BigUint::from_bytes_be(y)))
    } else {
        // A compressed base point is not compared, the other parameters identify the curve.
        None
    };
    Curve::by_params(&p, &a, &b, base.as_ref().map(|(x, y)| (x, y)), &n)
}

/// A certificate.
#[derive(Debug, Clone)]
pub(crate) struct Certificate<'a> {
    /// The signed part, `TBSCertificate`, as it is encoded.
    pub tbs: &'a [u8],

    /// `AlgorithmIdentifier` of the signature.
    pub signature_algorithm: Tlv<'a>,
    pub signature: &'a [u8],

    /// Two-letter country code of the issuer, upper-case.
    pub issuer_country: String,

    /// Two-letter country code of the subject, upper-case.
    pub subject_country: String,

    /// Validity as timestamps.
    pub not_before: i64,
    pub not_after: i64,

    /// `SubjectPublicKeyInfo` as it is encoded.
    pub spki: &'a [u8],
}

impl<'a> Certificate<'a> {
    pub fn parse(der: &'a [u8]) -> Result<Self> {
        let mut reader = single(der, TAG_SEQUENCE)?.reader();
        let tbs = reader.expect(TAG_SEQUENCE)?;
        let signature_algorithm = reader.expect(TAG_SEQUENCE)?;
        let signature = reader.expect(TAG_BIT_STRING)?.bit_string()?;

        let mut reader = tbs.reader();
        reader.optional(context(0))?; // version
        reader.expect(TAG_INTEGER)?; // serial number
        reader.expect(TAG_SEQUENCE)?; // signature algorithm
        let issuer = reader.expect(TAG_SEQUENCE)?;
        let mut validity = reader.expect(TAG_SEQUENCE)?.reader();
        let not_before = parse_time(&validity.read()?)?;
        let not_after = parse_time(&validity.read()?)?;
        let subject = reader.expect(TAG_SEQUENCE)?;
        let spki = reader.expect(TAG_SEQUENCE)?;

        Ok(Self {
            tbs: tbs.raw,
            signature_algorithm,
            signature,
            issuer_country: country_of_name(&issuer)?,
            subject_country: country_of_name(&subject)?,
            not_before,
            not_after,
            spki: spki.raw,
        })
    }

    /// Verifies that the certificate is signed with the key of the issuer.
    pub fn verify_signed_by(&self, issuer_spki: &[u8]) -> Result<()> {
        let algorithm =
            SignatureAlgorithm::from_algorithm_identifier(&self.signature_algorithm, None)?;
        PublicKey::from_spki(issuer_spki)?.verify(algorithm, self.tbs, self.signature)
    }
}

/// Returns the upper-case country of a `Name`.
fn country_of_name(name: &Tlv) -> Result<String> {
    // Name ::= SEQUENCE OF SET OF SEQUENCE { type OID, value }
    let mut reader = name.reader();
    while !reader.is_empty() {
        let mut set = reader.expect(TAG_SET)?.reader();
        while !set.is_empty() {
            let mut attribute = set.expect(TAG_SEQUENCE)?.reader();
            if attribute.expect(TAG_OID)?.value == oid(OID_COUNTRY_NAME) {
                let value = attribute.read()?.value;
                let country = std::str::from_utf8(value)
                    .context("Invalid country")?
                    .trim()
                    .to_uppercase();
                ensure!(
                    country.len() == 2 && country.bytes().all(|b| b.is_ascii_uppercase()),
                    "Invalid country"
                );
                return Ok(country);
            }
        }
    }
    bail!("Certificate name without country");
}

/// Converts `UTCTime` and `GeneralizedTime` to a timestamp.
fn parse_time(time: &Tlv) -> Result<i64> {
    // `YYMMDDhhmm[ss]Z` or `YYYYMMDDhhmm[ss]Z`
    let year_len = match time.tag {
        TAG_UTC_TIME => 2,
        TAG_GENERALIZED_TIME => 4,
        _ => bail!("Expected time"),
    };
    let text = time.value.strip_suffix(b"Z").unwrap_or(time.value);
    let (year, rest) = text.split_at_checked(year_len).context("Invalid time")?;
    ensure!(matches!(rest.len(), 8 | 10), "Invalid time");
    let number = |digits: &[u8]| -> Result<u32> {
        digits.iter().try_fold(0u32, |acc, digit| {
            ensure!(digit.is_ascii_digit(), "Invalid time");
            Ok(acc
                .wrapping_mul(10)
                .wrapping_add(u32::from(digit.wrapping_sub(b'0'))))
        })
    };
    let mut year = i32::try_from(number(year)?)?;
    if year_len == 2 {
        year = year.wrapping_add(if year < 50 { 2000 } else { 1900 });
    }
    let fields = rest.chunks(2).map(number).collect::<Result<Vec<u32>>>()?;
    let [month, day, hour, minute, ..] = fields.as_slice() else {
        bail!("Invalid time");
    };
    let second = fields.get(4).copied().unwrap_or(0);
    let time = NaiveDate::from_ymd_opt(year, *month, *day)
        .and_then(|date| date.and_hms_opt(*hour, *minute, second))
        .context("Invalid time")?;
    Ok(time.and_utc().timestamp())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_time() -> Result<()> {
        let time = |tag, text: &str| {
            let mut der = vec![tag, text.len() as u8];
            der.extend(text.as_bytes());
            parse_time(&single(&der, tag).unwrap())
        };
        assert_eq!(time(TAG_UTC_TIME, "700101000000Z")?, 0);
        assert_eq!(time(TAG_UTC_TIME, "150606100000Z")?, 1433584800);
        assert_eq!(time(TAG_GENERALIZED_TIME, "20500101000001Z")?, 2524608001);
        assert_eq!(time(TAG_UTC_TIME, "1506061000Z")?, 1433584800);
        assert!(time(TAG_UTC_TIME, "151306100000Z").is_err());
        assert!(time(TAG_UTC_TIME, "15").is_err());
        assert!(time(TAG_GENERALIZED_TIME, "2050xx01000001Z").is_err());
        Ok(())
    }

    #[test]
    fn test_digest_info_prefix() {
        // RFC 8017, section 9.2, note 1.
        assert_eq!(
            hex::encode(Hash::Sha1.digest_info_prefix()),
            "3021300906052b0e03021a05000414"
        );
        assert_eq!(
            hex::encode(Hash::Sha256.digest_info_prefix()),
            "3031300d060960864801650304020105000420"
        );
        assert_eq!(
            hex::encode(Hash::Sha512.digest_info_prefix()),
            "3051300d060960864801650304020305000440"
        );
        for hash in Hash::ALL {
            assert_eq!(hash.digest(b"abc").len(), hash.len());
            assert_eq!(Hash::from_id(hash.id()).unwrap(), hash);
            assert_eq!(Hash::from_oid(&hash.oid()).unwrap(), hash);
        }
    }
}

//! What a zkid proof states.
//!
//! The PDF417 barcode on the back of a Virginia driver's license or ID card
//! (card revision 04/2023, "VA version 2") is signed by the issuer:
//! the jurisdiction-specific element `ZVA` holds an ECDSA P-256 signature,
//! DER-encoded, then Ascii85-encoded and padded with spaces to 90 characters.
//! Signed is the SHA-256 digest of the whole barcode
//! with the 90 characters of the signature replaced by ASCII `0`.
//!
//! The statement of the proof is:
//! "I know a barcode that is signed by the Virginia DMV
//! and that contains this family name, this first name and this expiration date;
//! and I bind it to this OpenPGP fingerprint."
//! Everything else in the barcode (address, date of birth, customer number ...) stays secret.
//!
//! This crate checks the barcode in the clear, before a proof is created;
//! the circuit of the proof is in the crate `zkid-stark`.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod layout;

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use p256::ecdsa::signature::Verifier as _;
use p256::ecdsa::Signature;
use p256::ecdsa::VerifyingKey;

/// Version of the encoding of [`Claim`].
pub const CLAIM_VERSION: u8 = 1;

/// Issuer of Virginia licenses as written to the claim.
pub const ISSUER_US_VA: &str = "US-VA";

/// Issuer identification number of Virginia in the barcode header.
const IIN_VIRGINIA: &[u8] = b"636000";

/// Public key the Virginia DMV signs barcodes with (SEC1, uncompressed).
///
/// The DMV does not publish the key. It was recovered from the signatures
/// of the sample cards in the DMV's "Barcode Reader Calibration Sheet"
/// and is the only key that is consistent with all of them;
/// cards issued to real persons verify with it as well.
pub const VIRGINIA_DMV_PUBLIC_KEY: [u8; 65] = include!("dmv-key.in");

/// Length of the signature element in the barcode.
const SIGNATURE_CHARS: usize = 90;

/// Barcodes are about 560 bytes; this is the capacity of a PDF417 symbol.
pub const MAX_BARCODE_LEN: usize = 2710;

/// Longest fingerprint (OpenPGP v6: 32 bytes; v4: 20 bytes).
pub const MAX_FINGERPRINT_LEN: usize = 32;

/// Why a barcode or a claim was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// Not an AAMVA barcode.
    NotAamva,
    /// The card was not issued by Virginia.
    UnsupportedIssuer,
    /// The barcode has no signature; cards issued before 2023 are not signed.
    NotSigned,
    /// The signature element cannot be decoded.
    MalformedSignature,
    /// The signature is not from the Virginia DMV, or the barcode was changed or misread.
    BadSignature,
    /// A required data element is missing or has an unexpected format.
    MissingElement,
    /// The barcode is signed, but does not have the layout of "VA version 2" cards.
    UnsupportedLayout,
    /// The fingerprint has an unsupported length.
    BadFingerprint,
    /// The claim cannot be decoded.
    MalformedClaim,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Error::NotAamva => "not a driver's license barcode",
            Error::UnsupportedIssuer => "the card was not issued by Virginia",
            Error::NotSigned => "the barcode is not signed (card issued before 2023?)",
            Error::MalformedSignature => "the signature in the barcode cannot be decoded",
            Error::BadSignature => "the signature of the barcode is invalid",
            Error::MissingElement => "name or expiration date missing in the barcode",
            Error::UnsupportedLayout => "the barcode has an unsupported layout",
            Error::BadFingerprint => "unsupported fingerprint length",
            Error::MalformedClaim => "malformed claim",
        };
        f.write_str(msg)
    }
}

/// The public output of the proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    /// Who issued the document, e.g. `US-VA`.
    pub issuer: String,
    /// Fingerprint of the OpenPGP key the document is bound to.
    pub fingerprint: Vec<u8>,
    /// Family name as on the card (upper case).
    pub family_name: String,
    /// First given name as on the card (upper case).
    pub given_name: String,
    /// Expiration date of the card, `YYYYMMDD`.
    pub expires: String,
}

impl Claim {
    /// Encodes the claim as it is committed to the journal of the proof.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(CLAIM_VERSION);
        for field in [
            self.issuer.as_bytes(),
            &self.fingerprint,
            self.family_name.as_bytes(),
            self.given_name.as_bytes(),
            self.expires.as_bytes(),
        ] {
            // fields come from a barcode of at most MAX_BARCODE_LEN bytes
            out.extend_from_slice(&(field.len() as u16).to_be_bytes());
            out.extend_from_slice(field);
        }
        out
    }

    /// Decodes a claim from the journal of a proof.
    pub fn decode(bytes: &[u8]) -> Result<Self, Error> {
        let (&version, mut rest) = bytes.split_first().ok_or(Error::MalformedClaim)?;
        if version != CLAIM_VERSION {
            return Err(Error::MalformedClaim);
        }
        let mut next = || -> Result<&[u8], Error> {
            if rest.len() < 2 {
                return Err(Error::MalformedClaim);
            }
            let len = usize::from(u16::from_be_bytes([rest[0], rest[1]]));
            let field = rest.get(2..2 + len).ok_or(Error::MalformedClaim)?;
            rest = &rest[2 + len..];
            Ok(field)
        };
        let text = |bytes: &[u8]| -> Result<String, Error> {
            String::from_utf8(bytes.to_vec()).map_err(|_| Error::MalformedClaim)
        };
        let issuer = text(next()?)?;
        let fingerprint = next()?.to_vec();
        let family_name = text(next()?)?;
        let given_name = text(next()?)?;
        let expires = text(next()?)?;
        if !rest.is_empty()
            || !is_fingerprint_len(fingerprint.len())
            || expires.len() != 8
            || !expires.bytes().all(|b| b.is_ascii_digit())
        {
            return Err(Error::MalformedClaim);
        }
        Ok(Claim {
            issuer,
            fingerprint,
            family_name,
            given_name,
            expires,
        })
    }
}

fn is_fingerprint_len(len: usize) -> bool {
    len == 20 || len == 32
}

/// Checks that the barcode is signed by the Virginia DMV
/// and returns the claim binding the name on the card to the fingerprint.
pub fn check_barcode(barcode: &[u8], fingerprint: &[u8]) -> Result<Claim, Error> {
    Ok(signed_barcode(barcode, fingerprint)?.claim)
}

/// A barcode whose signature was verified, as needed for creating a proof.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedBarcode {
    /// What can be proven.
    pub claim: Claim,
    /// The signed message: the barcode with the characters of the signature replaced by `0`.
    pub message: [u8; layout::BARCODE_LEN],
    /// `r` of the signature, big-endian.
    pub r: [u8; 32],
    /// `s` of the signature, big-endian.
    pub s: [u8; 32],
}

/// Checks that the barcode is signed by the Virginia DMV and has the supported layout.
pub fn signed_barcode(raw: &[u8], fingerprint: &[u8]) -> Result<SignedBarcode, Error> {
    if !is_fingerprint_len(fingerprint.len()) {
        return Err(Error::BadFingerprint);
    }
    let barcode = Barcode::parse(raw)?;
    let signature = barcode.verify_signature()?;
    if !layout::matches(raw) || barcode.signature != layout::SIGNATURE {
        return Err(Error::UnsupportedLayout);
    }
    let field = |range: core::ops::Range<usize>| -> &[u8] { &raw[range] };
    let claim = claim_from_fields(
        fingerprint,
        field(layout::FAMILY_NAME),
        field(layout::GIVEN_NAME),
        field(layout::EXPIRES),
    )?;
    // The layout is what the STARK reads, the elements are what a barcode reader shows.
    if barcode.element(b"DCS")? != claim.family_name || barcode.element(b"DAC")? != claim.given_name
    {
        return Err(Error::UnsupportedLayout);
    }

    let mut message = [0u8; layout::BARCODE_LEN];
    message.copy_from_slice(raw);
    message[layout::SIGNATURE].fill(b'0');
    Ok(SignedBarcode {
        claim,
        message,
        r: signature.r().to_bytes().into(),
        s: signature.s().to_bytes().into(),
    })
}

/// Builds the claim from the fields as they are in the barcode, i.e. padded with spaces.
pub fn claim_from_fields(
    fingerprint: &[u8],
    family_name: &[u8],
    given_name: &[u8],
    expires: &[u8],
) -> Result<Claim, Error> {
    if !is_fingerprint_len(fingerprint.len()) {
        return Err(Error::BadFingerprint);
    }
    let text = |bytes: &[u8]| -> Result<String, Error> {
        // names are printable ASCII
        if !bytes.iter().all(|&b| (0x20..0x7f).contains(&b)) {
            return Err(Error::MissingElement);
        }
        let text = core::str::from_utf8(bytes).map_err(|_| Error::MissingElement)?;
        Ok(String::from(text.trim_matches(' ')))
    };
    let family_name = text(family_name)?;
    let given_name = text(given_name)?;
    // dates of US cards are MMDDYYYY
    if expires.len() != 8 || !expires.iter().all(|b| b.is_ascii_digit()) {
        return Err(Error::MissingElement);
    }
    let expires = text(expires)?;
    let mut date = String::with_capacity(8);
    date.push_str(&expires[4..8]);
    date.push_str(&expires[0..4]);
    if family_name.is_empty() || given_name.is_empty() {
        return Err(Error::MissingElement);
    }
    Ok(Claim {
        issuer: String::from(ISSUER_US_VA),
        fingerprint: fingerprint.to_vec(),
        family_name,
        given_name,
        expires: date,
    })
}

/// Returns whether the signature over the message is from the Virginia DMV.
fn verify_dmv_signature(message: &[u8], signature: &Signature) -> bool {
    let Ok(key) = VerifyingKey::from_sec1_bytes(&VIRGINIA_DMV_PUBLIC_KEY) else {
        return false;
    };
    // hashes the message with SHA-256
    key.verify(message, signature).is_ok()
}

/// A barcode as defined by the AAMVA DL/ID Card Design Standard, annex D.
struct Barcode<'a> {
    raw: &'a [u8],
    /// The subfile with the data of the holder, without the subfile type.
    holder: &'a [u8],
    /// Position of the 90 characters of the signature in `raw`.
    signature: core::ops::Range<usize>,
}

impl<'a> Barcode<'a> {
    fn parse(raw: &'a [u8]) -> Result<Self, Error> {
        // compliance indicator, data element separator, record separator, segment terminator,
        // file type, IIN (6), AAMVA version (2), jurisdiction version (2), number of entries (2)
        if raw.len() > MAX_BARCODE_LEN || raw.len() < 21 || &raw[..9] != b"@\n\x1e\rANSI " {
            return Err(Error::NotAamva);
        }
        if &raw[9..15] != IIN_VIRGINIA {
            return Err(Error::UnsupportedIssuer);
        }
        let entries = number(&raw[19..21])?;

        let mut holder = None;
        let mut signature = None;
        for i in 0..entries {
            // subfile designator: type (2), offset (4), length (4)
            let designator = raw.get(21 + i * 10..31 + i * 10).ok_or(Error::NotAamva)?;
            let kind = &designator[..2];
            let offset = number(&designator[2..6])?;
            let length = number(&designator[6..10])?;
            let subfile = raw.get(offset..offset + length).ok_or(Error::NotAamva)?;
            if subfile.len() < 2 || &subfile[..2] != kind {
                return Err(Error::NotAamva);
            }
            match kind {
                b"DL" | b"ID" if holder.is_none() => holder = Some(&subfile[2..]),
                b"ZV" if signature.is_none() => {
                    // the first element directly follows the subfile type
                    if subfile.len() >= 5 + SIGNATURE_CHARS && &subfile[2..5] == b"ZVA" {
                        signature = Some(offset + 5..offset + 5 + SIGNATURE_CHARS);
                    }
                }
                _ => {}
            }
        }
        Ok(Barcode {
            raw,
            holder: holder.ok_or(Error::NotAamva)?,
            signature: signature.ok_or(Error::NotSigned)?,
        })
    }

    fn verify_signature(&self) -> Result<Signature, Error> {
        let encoded = &self.raw[self.signature.clone()];
        let end = encoded
            .iter()
            .rposition(|&b| b != b' ')
            .map_or(0, |pos| pos + 1);
        let der = ascii85_decode(&encoded[..end]).ok_or(Error::MalformedSignature)?;
        let signature = Signature::from_der(&der).map_err(|_| Error::MalformedSignature)?;

        let mut message = self.raw.to_vec();
        message[self.signature.clone()].fill(b'0');

        if verify_dmv_signature(&message, &signature) {
            Ok(signature)
        } else {
            Err(Error::BadSignature)
        }
    }

    /// Returns the value of a data element of the holder, without the padding.
    fn element(&self, id: &[u8; 3]) -> Result<&'a str, Error> {
        // elements are separated by line feeds, the subfile ends with a carriage return
        for element in self.holder.split(|&b| b == b'\n' || b == b'\r') {
            if element.len() >= 3 && &element[..3] == id {
                let value = &element[3..];
                // names are printable ASCII or Latin-1; the claim is restricted to ASCII
                if !value.iter().all(|&b| (0x20..0x7f).contains(&b)) {
                    return Err(Error::MissingElement);
                }
                let value = core::str::from_utf8(value).map_err(|_| Error::MissingElement)?;
                return Ok(value.trim_matches(' '));
            }
        }
        Err(Error::MissingElement)
    }
}

fn number(digits: &[u8]) -> Result<usize, Error> {
    let mut value = 0usize;
    for &digit in digits {
        if !digit.is_ascii_digit() {
            return Err(Error::NotAamva);
        }
        value = value * 10 + usize::from(digit - b'0');
    }
    Ok(value)
}

/// Decodes Ascii85 (characters `!` to `u`, no `z` abbreviation, no delimiters).
fn ascii85_decode(input: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(input.len() / 5 * 4 + 4);
    for chunk in input.chunks(5) {
        if chunk.len() == 1 {
            return None;
        }
        let mut value: u64 = 0;
        for i in 0..5 {
            // a short last group is padded with the highest digit
            let c = *chunk.get(i).unwrap_or(&b'u');
            if !(b'!'..=b'u').contains(&c) {
                return None;
            }
            value = value * 85 + u64::from(c - b'!');
        }
        let value = u32::try_from(value).ok()?;
        out.extend_from_slice(&value.to_be_bytes()[..chunk.len() - 1]);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Barcodes of the sample cards (fictitious persons) published by the Virginia DMV in
    // https://www.dmv.virginia.gov/general/news/pdf/barcode_calibration.pdf
    const SAMPLE_DL: &[u8] = include_bytes!("../test-data/va-sample-dl.bin");
    const SAMPLE_CDL: &[u8] = include_bytes!("../test-data/va-sample-cdl.bin");
    const SAMPLE_ID: &[u8] = include_bytes!("../test-data/va-sample-id.bin");
    const SAMPLE_UNSIGNED: &[u8] = include_bytes!("../test-data/va-sample-2021-unsigned.bin");

    const FPR: [u8; 20] = [0xab; 20];

    #[test]
    fn test_samples() {
        let claim = check_barcode(SAMPLE_DL, &FPR).unwrap();
        assert_eq!(claim.issuer, "US-VA");
        assert_eq!(claim.family_name, "REYES");
        assert_eq!(claim.given_name, "RICHARD");
        assert_eq!(claim.expires, "20310105");
        assert_eq!(claim.fingerprint, FPR);

        let claim = check_barcode(SAMPLE_CDL, &FPR).unwrap();
        assert_eq!(claim.family_name, "BAILEY");
        assert_eq!(claim.given_name, "WESTON");
        assert_eq!(claim.expires, "20310501");

        let claim = check_barcode(SAMPLE_ID, &[1; 32]).unwrap();
        assert_eq!(claim.family_name, "SARKO");
        assert_eq!(claim.expires, "20310323");
    }

    #[test]
    fn test_claim_roundtrip() {
        let claim = check_barcode(SAMPLE_DL, &FPR).unwrap();
        let encoded = claim.encode();
        assert_eq!(Claim::decode(&encoded).unwrap(), claim);
        assert_eq!(
            Claim::decode(&encoded[..encoded.len() - 1]),
            Err(Error::MalformedClaim)
        );
        let mut longer = encoded.clone();
        longer.push(0);
        assert_eq!(Claim::decode(&longer), Err(Error::MalformedClaim));
        assert_eq!(Claim::decode(&[]), Err(Error::MalformedClaim));
    }

    #[test]
    fn test_input() {}

    #[test]
    fn test_unsigned_card() {
        assert_eq!(check_barcode(SAMPLE_UNSIGNED, &FPR), Err(Error::NotSigned));
    }

    #[test]
    fn test_every_changed_byte_is_detected() {
        for i in 0..SAMPLE_DL.len() {
            let mut changed = SAMPLE_DL.to_vec();
            changed[i] ^= 1;
            assert!(
                check_barcode(&changed, &FPR).is_err(),
                "change of byte {i} not detected"
            );
        }
    }

    #[test]
    fn test_other_issuer() {
        let mut other = SAMPLE_DL.to_vec();
        other[9..15].copy_from_slice(b"636014"); // California
        assert_eq!(check_barcode(&other, &FPR), Err(Error::UnsupportedIssuer));
        assert_eq!(check_barcode(b"hello", &FPR), Err(Error::NotAamva));
        assert_eq!(check_barcode(&[], &FPR), Err(Error::NotAamva));
    }

    #[test]
    fn test_name_cannot_be_swapped() {
        // a forged name invalidates the signature
        let text = SAMPLE_DL.to_vec();
        let pos = text.windows(8).position(|w| w == b"DCSREYES").unwrap();
        let mut forged = text.clone();
        forged[pos + 3..pos + 8].copy_from_slice(b"SMITH");
        assert_eq!(check_barcode(&forged, &FPR), Err(Error::BadSignature));
    }

    #[test]
    fn test_ascii85() {
        assert_eq!(ascii85_decode(b"87cURDZ").unwrap(), b"Hello");
        assert_eq!(ascii85_decode(b"").unwrap(), b"");
        assert_eq!(ascii85_decode(b"8"), None);
        assert_eq!(ascii85_decode(b"87cUz"), None);
        assert_eq!(ascii85_decode(b"uuuuu"), None); // overflow
    }
}

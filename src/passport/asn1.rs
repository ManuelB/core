//! Minimal reader for BER/DER-encoded ASN.1 structures.
//!
//! Signatures are computed over the bytes as they are encoded,
//! and the files of electronic passports are not always encoded canonically.
//! This reader therefore does not decode into structures and re-encode,
//! but hands out the original bytes of each element.

use anyhow::{Context as _, Result, bail, ensure};

pub(crate) const TAG_INTEGER: u8 = 0x02;
pub(crate) const TAG_BIT_STRING: u8 = 0x03;
pub(crate) const TAG_OCTET_STRING: u8 = 0x04;
pub(crate) const TAG_OID: u8 = 0x06;
pub(crate) const TAG_UTC_TIME: u8 = 0x17;
pub(crate) const TAG_GENERALIZED_TIME: u8 = 0x18;
pub(crate) const TAG_SEQUENCE: u8 = 0x30;
pub(crate) const TAG_SET: u8 = 0x31;

/// Tag of the context-specific constructed element `[n]`.
pub(crate) const fn context(n: u8) -> u8 {
    0xa0 | n
}

/// An element: tag, length and value.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Tlv<'a> {
    pub tag: u8,

    /// The value without tag and length.
    pub value: &'a [u8],

    /// The whole element including tag and length.
    pub raw: &'a [u8],
}

impl<'a> Tlv<'a> {
    /// Returns a reader for the elements inside of this element.
    pub fn reader(&self) -> Reader<'a> {
        Reader::new(self.value)
    }

    /// Returns the magnitude of a non-negative INTEGER without leading zeros.
    pub fn uint(&self) -> Result<&'a [u8]> {
        ensure!(self.tag == TAG_INTEGER, "Expected INTEGER");
        let first = self.value.first().context("Empty INTEGER")?;
        ensure!(first & 0x80 == 0, "Negative INTEGER");
        let zeros = self.value.iter().take_while(|byte| **byte == 0).count();
        Ok(self.value.get(zeros..).unwrap_or_default())
    }

    /// Returns a small non-negative INTEGER.
    pub fn small_uint(&self) -> Result<u32> {
        let bytes = self.uint()?;
        ensure!(bytes.len() <= 4, "INTEGER is too large");
        Ok(bytes
            .iter()
            .fold(0u32, |acc, byte| (acc << 8) | u32::from(*byte)))
    }

    /// Returns the bytes of a BIT STRING consisting of whole bytes.
    pub fn bit_string(&self) -> Result<&'a [u8]> {
        ensure!(self.tag == TAG_BIT_STRING, "Expected BIT STRING");
        match self.value.split_first() {
            Some((0, bytes)) => Ok(bytes),
            _ => bail!("BIT STRING does not consist of whole bytes"),
        }
    }
}

/// Reads elements one after the other.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Reader<'a> {
    data: &'a [u8],
}

impl<'a> Reader<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Self { data }
    }

    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Returns the tag of the next element.
    pub fn peek_tag(&self) -> Option<u8> {
        self.data.first().copied()
    }

    /// Reads the next element.
    pub fn read(&mut self) -> Result<Tlv<'a>> {
        let data = self.data;
        let (&tag, rest) = data
            .split_first()
            .ok_or_else(|| anyhow::anyhow!("Unexpected end"))?;
        ensure!(tag & 0x1f != 0x1f, "Multi-byte tags are not supported");
        let (&first, rest) = rest
            .split_first()
            .ok_or_else(|| anyhow::anyhow!("Unexpected end"))?;
        let (len, header_len) = if first < 0x80 {
            (usize::from(first), 2)
        } else {
            let len_len = usize::from(first & 0x7f);
            ensure!(len_len != 0, "Indefinite lengths are not supported");
            ensure!(len_len <= 4, "Invalid length");
            let len = rest
                .get(..len_len)
                .context("Invalid length")?
                .iter()
                .fold(0usize, |acc, byte| (acc << 8) | usize::from(*byte));
            (len, len_len.saturating_add(2))
        };
        let end = header_len
            .checked_add(len)
            .context("Element is longer than the data")?;
        let (raw, remaining) = data
            .split_at_checked(end)
            .context("Element is longer than the data")?;
        self.data = remaining;
        Ok(Tlv {
            tag,
            value: raw.get(header_len..).context("Invalid length")?,
            raw,
        })
    }

    /// Reads the next element which must have the given tag.
    pub fn expect(&mut self, tag: u8) -> Result<Tlv<'a>> {
        let tlv = self.read()?;
        ensure!(
            tlv.tag == tag,
            "Expected tag {tag:#04x}, found {:#04x}",
            tlv.tag
        );
        Ok(tlv)
    }

    /// Reads the next element if it has the given tag.
    pub fn optional(&mut self, tag: u8) -> Result<Option<Tlv<'a>>> {
        if self.peek_tag() == Some(tag) {
            Ok(Some(self.read()?))
        } else {
            Ok(None)
        }
    }

    /// Reads all remaining elements.
    pub fn read_all(&mut self) -> Result<Vec<Tlv<'a>>> {
        let mut elements = Vec::new();
        while !self.is_empty() {
            elements.push(self.read()?);
        }
        Ok(elements)
    }
}

/// Reads the only element the data consists of.
pub(crate) fn single(data: &[u8], tag: u8) -> Result<Tlv<'_>> {
    let mut reader = Reader::new(data);
    let tlv = reader.expect(tag)?;
    ensure!(reader.is_empty(), "Trailing data");
    Ok(tlv)
}

/// Returns the DER encoding of an object identifier like `1.2.840.113549.1.7.2`
/// without tag and length.
pub(crate) fn oid(dotted: &str) -> Vec<u8> {
    let mut arcs = dotted.split('.').map(|arc| {
        arc.parse::<u64>()
            .expect("object identifiers in the source are valid")
    });
    let first = arcs.next().unwrap_or_default();
    let second = arcs.next().unwrap_or_default();
    let mut out = vec![(first * 40 + second) as u8];
    for arc in arcs {
        let mut chunk = vec![(arc & 0x7f) as u8];
        let mut rest = arc >> 7;
        while rest > 0 {
            chunk.push((rest & 0x7f) as u8 | 0x80);
            rest >>= 7;
        }
        out.extend(chunk.iter().rev());
    }
    out
}

/// Encodes the length of an element.
pub(crate) fn encode_len(len: usize) -> Vec<u8> {
    if len < 0x80 {
        vec![len as u8]
    } else {
        let bytes: Vec<u8> = len
            .to_be_bytes()
            .into_iter()
            .skip_while(|byte| *byte == 0)
            .collect();
        let mut out = vec![0x80 | bytes.len() as u8];
        out.extend(bytes);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_reader() -> Result<()> {
        let data = hex::decode("300a02010504053132333435").unwrap();
        let seq = single(&data, TAG_SEQUENCE)?;
        assert_eq!(seq.raw, data);
        let mut reader = seq.reader();
        assert_eq!(reader.expect(TAG_INTEGER)?.small_uint()?, 5);
        assert!(reader.optional(TAG_BIT_STRING)?.is_none());
        assert_eq!(reader.expect(TAG_OCTET_STRING)?.value, b"12345");
        assert!(reader.is_empty());
        assert!(reader.read().is_err());

        // Long form of the length, also if not minimal.
        let mut data = vec![0x04, 0x82, 0x01, 0x00];
        data.extend(vec![7u8; 256]);
        assert_eq!(single(&data, TAG_OCTET_STRING)?.value.len(), 256);
        let data = [0x04, 0x83, 0x00, 0x00, 0x01, 0x09];
        assert_eq!(single(&data, TAG_OCTET_STRING)?.value, &[9]);

        // Truncated, indefinite, trailing data.
        assert!(single(&[0x04, 0x05, 1, 2], TAG_OCTET_STRING).is_err());
        assert!(single(&[0x30, 0x80, 0, 0], TAG_SEQUENCE).is_err());
        assert!(single(&[0x04, 0x01, 1, 2], TAG_OCTET_STRING).is_err());
        assert!(single(&[0x04, 0x85, 1, 1, 1, 1, 1], TAG_OCTET_STRING).is_err());
        assert!(single(&[0x04], TAG_OCTET_STRING).is_err());
        assert!(single(&[], TAG_OCTET_STRING).is_err());
        Ok(())
    }

    #[test]
    fn test_integers() -> Result<()> {
        assert_eq!(
            single(&[2, 3, 0, 0x80, 1], TAG_INTEGER)?.uint()?,
            &[0x80, 1]
        );
        assert!(single(&[2, 1, 0x80], TAG_INTEGER)?.uint().is_err());
        assert!(single(&[2, 0], TAG_INTEGER)?.uint().is_err());
        assert!(
            single(&[2, 5, 1, 0, 0, 0, 0], TAG_INTEGER)?
                .small_uint()
                .is_err()
        );
        assert_eq!(
            single(&[3, 2, 0, 0xff], TAG_BIT_STRING)?.bit_string()?,
            &[0xff]
        );
        assert!(
            single(&[3, 2, 1, 0xfe], TAG_BIT_STRING)?
                .bit_string()
                .is_err()
        );
        Ok(())
    }

    #[test]
    fn test_oid() {
        assert_eq!(
            hex::encode(oid("1.2.840.113549.1.7.2")),
            "2a864886f70d010702"
        );
        assert_eq!(hex::encode(oid("2.23.136.1.1.1")), "678108010101");
        assert_eq!(hex::encode(oid("2.5.4.6")), "550406");
        assert_eq!(encode_len(5), vec![5]);
        assert_eq!(encode_len(200), vec![0x81, 200]);
        assert_eq!(encode_len(300), vec![0x82, 1, 44]);
    }
}

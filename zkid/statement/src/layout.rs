//! Fixed layout of the barcode of Virginia cards, "VA version 2" (card revision 04/2023).
//!
//! All data elements are padded to a fixed length, so every element is at a fixed position
//! and the barcode always has [`BARCODE_LEN`] bytes.
//! The STARK relies on this: it reads name and expiration date at fixed positions
//! and checks all structural bytes (header, element IDs, separators),
//! so that a barcode with another layout cannot be used.

use core::ops::Range;

/// Length of the barcode.
pub const BARCODE_LEN: usize = 559;

/// Value of the family name, `DCS`, padded with spaces.
pub const FAMILY_NAME: Range<usize> = 89..129;

/// Value of the first given name, `DAC`, padded with spaces.
pub const GIVEN_NAME: Range<usize> = 133..173;

/// Value of the expiration date, `DBA`, `MMDDYYYY`.
pub const EXPIRES: Range<usize> = 77..85;

/// The 90 characters of the signature in the element `ZVA`.
pub const SIGNATURE: Range<usize> = 468..558;

/// Compliance indicator, separators, file type, IIN of Virginia,
/// AAMVA version 10, jurisdiction version 02, 2 subfiles.
const HEADER: &[u8] = b"@\n\x1e\rANSI 636000100202";

/// Data elements of the subfile of the holder: ID, position of the ID, length of the value.
const ELEMENTS: [(&[u8; 3], usize, usize); 28] = [
    (b"DCA", 43, 4),
    (b"DCB", 51, 10),
    (b"DCD", 65, 5),
    (b"DBA", 74, 8),
    (b"DCS", 86, 40),
    (b"DAC", 130, 40),
    (b"DAD", 174, 40),
    (b"DBD", 218, 8),
    (b"DBB", 230, 8),
    (b"DBC", 242, 1),
    (b"DAY", 247, 3),
    (b"DAU", 254, 6),
    (b"DAG", 264, 35),
    (b"DAI", 303, 20),
    (b"DAJ", 327, 2),
    (b"DAK", 333, 9),
    (b"DAQ", 346, 12),
    (b"DCF", 362, 12),
    (b"DCG", 378, 3),
    (b"DDE", 385, 1),
    (b"DDF", 390, 1),
    (b"DDG", 395, 1),
    (b"DCK", 400, 16),
    (b"DCU", 420, 5),
    (b"DDA", 429, 1),
    (b"DDB", 434, 8),
    (b"DDC", 446, 8),
    (b"DDD", 458, 1),
];

/// Returns the bytes every barcode with this layout has in common,
/// `None` for bytes that differ from card to card.
///
/// The characters of the signature are returned as `0`:
/// this is the message that is signed.
pub fn template() -> [Option<u8>; BARCODE_LEN] {
    let mut template = [None; BARCODE_LEN];
    let mut put = |pos: usize, bytes: &[u8]| {
        for (i, &byte) in bytes.iter().enumerate() {
            template[pos + i] = Some(byte);
        }
    };
    put(0, HEADER);
    // Subfile designators: type (DL or ID, not fixed), offset and length.
    put(23, b"00410422");
    put(31, b"ZV04630096");
    // The subfile of the holder starts with its type at 41.
    for (i, (id, pos, len)) in ELEMENTS.iter().enumerate() {
        put(*pos, *id);
        // Elements end with a line feed, the subfile ends with a carriage return.
        let terminator = if i + 1 == ELEMENTS.len() {
            b"\r"
        } else {
            b"\n"
        };
        put(pos + 3 + len, terminator);
    }
    put(463, b"ZVZVA");
    put(SIGNATURE.start, &[b'0'; 90]);
    put(558, b"\r");
    template
}

/// Returns whether the barcode has this layout.
pub fn matches(barcode: &[u8]) -> bool {
    barcode.len() == BARCODE_LEN
        && template()
            .iter()
            .zip(barcode)
            .enumerate()
            .all(|(pos, (expected, byte))| {
                SIGNATURE.contains(&pos) || expected.is_none_or(|expected| expected == *byte)
            })
        // values are printable ASCII
        && barcode[41..462]
            .iter()
            .all(|&byte| byte == b'\n' || (0x20..0x7f).contains(&byte))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_elements_are_contiguous() {
        let mut pos = 43;
        for (_id, start, len) in ELEMENTS {
            assert_eq!(start, pos);
            pos = start + 3 + len + 1;
        }
        assert_eq!(pos, 463);
        let template = template();
        assert_eq!(template[462], Some(b'\r'));
        assert_eq!(&ELEMENTS[4].0[..], b"DCS");
        assert_eq!(
            FAMILY_NAME,
            ELEMENTS[4].1 + 3..ELEMENTS[4].1 + 3 + ELEMENTS[4].2
        );
        assert_eq!(
            GIVEN_NAME,
            ELEMENTS[5].1 + 3..ELEMENTS[5].1 + 3 + ELEMENTS[5].2
        );
        assert_eq!(
            EXPIRES,
            ELEMENTS[3].1 + 3..ELEMENTS[3].1 + 3 + ELEMENTS[3].2
        );
        // name and expiration date are not part of the template
        for pos in FAMILY_NAME.chain(GIVEN_NAME).chain(EXPIRES) {
            assert_eq!(template[pos], None);
        }
        assert_eq!(template[FAMILY_NAME.start - 1], Some(b'S'));
        assert_eq!(template[FAMILY_NAME.end], Some(b'\n'));
    }
}

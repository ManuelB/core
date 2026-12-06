//! Which row of the trace does what, and the columns of the main and the preprocessed trace.
//!
//! The trace has a fixed schedule: the barcode has a fixed length, so the number of SHA-256 blocks
//! and of all other steps is known. Everything that controls the computation is therefore
//! part of the preprocessed trace, which the verifier knows; the prover cannot change the program.

use zkid_statement::layout;

/// Number of rows of the trace.
pub const LOG_ROWS: usize = 11;
pub const ROWS: usize = 1 << LOG_ROWS;

// --- rows ---

/// SHA-256 blocks of the padded message.
pub const BLOCKS: usize = 9;
/// Rows per block: 64 rounds and one row with the state after the last round.
pub const BLOCK_ROWS: usize = 65;
/// Row holding the digest of the message.
pub const ROW_DIGEST: usize = BLOCKS * BLOCK_ROWS;
/// Introduces `s`.
pub const ROW_SI: usize = ROW_DIGEST + 1;
/// `s * sinv = 1 (mod n)`, i.e. `s` is not zero.
pub const ROW_SINV: usize = ROW_SI + 1;
/// `s * u1 = z (mod n)`.
pub const ROW_U1: usize = ROW_SINV + 1;
/// Adds a multiple of `G` for each window of `u1`.
pub const ROW_G: usize = ROW_U1 + 1;
/// Windows of 2 bits per scalar.
pub const WINDOWS: usize = 128;
/// Rows per point addition.
pub const ADD_ROWS: usize = 4;
/// Introduces `r`.
pub const ROW_RI: usize = ROW_G + WINDOWS * ADD_ROWS;
/// `r * rinv = 1 (mod n)`, i.e. `r` is not zero.
pub const ROW_RINV: usize = ROW_RI + 1;
/// `s * u2 = r (mod n)`.
pub const ROW_U2: usize = ROW_RINV + 1;
/// Adds a multiple of the key `Q` for each window of `u2`.
pub const ROW_Q: usize = ROW_U2 + 1;
/// Adds the constant that removes the offsets, giving the point `R`.
pub const ROW_FIX: usize = ROW_Q + WINDOWS * ADD_ROWS;
/// The x-coordinate of `R` is less than the prime `p`.
pub const ROW_XC: usize = ROW_FIX + ADD_ROWS;
/// The x-coordinate of `R` is `r` or `r + n`.
pub const ROW_RC: usize = ROW_XC + 1;
/// Rows that are used.
pub const USED_ROWS: usize = ROW_RC + 1;

const _: () = assert!(USED_ROWS <= ROWS);
const _: () =
    assert!(layout::BARCODE_LEN + 9 <= BLOCKS * 64 && layout::BARCODE_LEN + 9 > (BLOCKS - 1) * 64);

// --- main trace ---

/// Columns that hold bits, with a different meaning in SHA-256 rows and in multiplication rows.
pub const POOL: usize = 0;
/// SHA-256: bits of the working variables `a` to `h`.
pub const ST: usize = POOL;
/// SHA-256: bits of the last 16 words of the message schedule, the current word is the last.
pub const WW: usize = ST + 8 * 32;
/// SHA-256: bits of the carries of the additions.
pub const SC: usize = WW + 16 * 32;
/// Multiplication: bits of the new 256-bit value `N` of the row.
pub const NB: usize = POOL;
/// Multiplication: bits of the quotient, shifted by `2^257`.
pub const QB: usize = NB + 256;
pub const Q_BITS: usize = 258;
/// Multiplication: bits of the carries, shifted by `2^14`.
pub const CB: usize = QB + Q_BITS;
pub const CARRIES: usize = 63;
pub const CARRY_BITS: usize = 15;
pub const POOL_BITS: usize = CB + CARRIES * CARRY_BITS;

const _: () = assert!(SC + 16 <= POOL_BITS);

/// Number of 8-bit limbs of a 256-bit number.
pub const LIMBS: usize = 32;
/// Multiplication: the factors.
pub const X: usize = POOL_BITS;
pub const Y: usize = X + LIMBS;
/// Registers: values kept from one row to later rows.
/// The point the multiples are added to.
pub const RAX: usize = Y + LIMBS;
pub const RAY: usize = RAX + LIMBS;
/// Slope of the line through the two points that are added.
pub const RL: usize = RAY + LIMBS;
/// x-coordinate of the sum.
pub const RC: usize = RL + LIMBS;
/// `s` and `r` of the signature, the digest `z`.
pub const RS: usize = RC + LIMBS;
pub const RR: usize = RS + LIMBS;
pub const RZ: usize = RR + LIMBS;
/// SHA-256: the hash value before the block, as 16-bit halves.
pub const HREG: usize = RZ + LIMBS;
/// The windows of the scalar that are not yet used, the next one first.
pub const SR: usize = HREG + 16;
/// Which entry of the table is added: one bit for each value of the window.
pub const OH: usize = SR + WINDOWS;
pub const TABLE_ENTRIES: usize = 4;
pub const WIDTH: usize = OH + TABLE_ENTRIES;

// --- preprocessed trace ---

/// SHA-256 round.
pub const S_ROUND: usize = 0;
/// The message schedule moves on to the next row.
pub const S_SHIFT: usize = 1;
/// The word of the next row is computed from the schedule (not taken from the message).
pub const S_SCHED: usize = 2;
/// Row after the last round: the next row starts with the new hash value.
pub const S_FINAL: usize = 3;
/// First row: the hash value is the initial value.
pub const S_INIT: usize = 4;
/// First row of a block.
pub const S_START: usize = 5;
/// Row with the digest.
pub const S_DIGEST: usize = 6;
/// Round constant as 16-bit halves.
pub const K_LO: usize = 7;
pub const K_HI: usize = 8;
/// For each byte of the message word: whether it is fixed, and its value.
pub const MC: usize = 9;
pub const CV: usize = MC + 4;
/// For each byte of the message word: whether it is public.
pub const MP: usize = CV + 4;
/// Which word of the public values the row is compared with.
pub const PS: usize = MP + 4;
/// Multiplication row.
pub const S_MM: usize = PS + PUBLIC_WORDS;
/// The modulus is the group order `n` (else the prime `p`).
pub const S_MODN: usize = S_MM + 1;
/// Kinds of multiplication rows.
pub const T_SI: usize = S_MODN + 1;
pub const T_SINV: usize = T_SI + 1;
pub const T_U1: usize = T_SINV + 1;
pub const T_RI: usize = T_U1 + 1;
pub const T_RINV: usize = T_RI + 1;
pub const T_U2: usize = T_RINV + 1;
pub const T_E0: usize = T_U2 + 1;
pub const T_E1: usize = T_E0 + 1;
pub const T_E2: usize = T_E1 + 1;
pub const T_E3: usize = T_E2 + 1;
pub const T_XC: usize = T_E3 + 1;
pub const T_RC: usize = T_XC + 1;
/// The register has the same value in the next row.
pub const KEEP_RS: usize = T_RC + 1;
pub const KEEP_RR: usize = KEEP_RS + 1;
pub const KEEP_RZ: usize = KEEP_RR + 1;
pub const KEEP_RA: usize = KEEP_RZ + 1;
pub const KEEP_SR: usize = KEEP_RA + 1;
/// The points that can be added in this row: x- and y-coordinate as limbs.
pub const TAB: usize = KEEP_SR + 1;
pub const PRE_WIDTH: usize = TAB + TABLE_ENTRIES * 2 * LIMBS;

// --- public values ---

/// Words of the message with public bytes: expiration date, family name, given name.
pub const PUBLIC_WORDS: usize = 25;
/// Two 16-bit halves for each public word, then the fingerprint and its length.
pub const PV_FINGERPRINT: usize = 2 * PUBLIC_WORDS;
pub const NUM_PUBLIC_VALUES: usize = PV_FINGERPRINT + 33;

/// Returns whether the byte of the barcode is public.
pub fn is_public(pos: usize) -> bool {
    layout::EXPIRES.contains(&pos)
        || layout::FAMILY_NAME.contains(&pos)
        || layout::GIVEN_NAME.contains(&pos)
}

/// Returns the message words (index of the 4 bytes in the message) that have public bytes.
pub fn public_words() -> Vec<usize> {
    let words: Vec<usize> = (0..BLOCKS * 16)
        .filter(|word| (0..4).any(|byte| is_public(word * 4 + byte)))
        .collect();
    assert_eq!(words.len(), PUBLIC_WORDS);
    words
}

/// Returns the row of the round that uses the message word.
pub fn message_row(word: usize) -> usize {
    (word / 16) * BLOCK_ROWS + word % 16
}

/// Returns the message that is hashed with the padding of SHA-256,
/// `None` for bytes that are not fixed by the layout.
pub fn padded_template() -> Vec<Option<u8>> {
    let mut template: Vec<Option<u8>> = layout::template().to_vec();
    template.push(Some(0x80));
    template.resize(BLOCKS * 64 - 8, Some(0));
    let bits = (layout::BARCODE_LEN as u64) * 8;
    template.extend(bits.to_be_bytes().map(Some));
    template
}

pub const SHA_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub const SHA_IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// The prime of the field of P-256, little-endian bytes.
pub const P_LIMBS: [u8; 32] = le_bytes([
    0xffffffff, 0x00000001, 0x00000000, 0x00000000, 0x00000000, 0xffffffff, 0xffffffff, 0xffffffff,
]);

/// The order of the group of P-256, little-endian bytes.
pub const N_LIMBS: [u8; 32] = le_bytes([
    0xffffffff, 0x00000000, 0xffffffff, 0xffffffff, 0xbce6faad, 0xa7179e84, 0xf3b9cac2, 0xfc632551,
]);

/// Converts big-endian words to little-endian bytes.
const fn le_bytes(words: [u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 8 {
        let word = words[7 - i].to_le_bytes();
        out[4 * i] = word[0];
        out[4 * i + 1] = word[1];
        out[4 * i + 2] = word[2];
        out[4 * i + 3] = word[3];
        i += 1;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_schedule() {
        assert_eq!(ROW_DIGEST, 585);
        assert_eq!(USED_ROWS, 1622);
        assert_eq!(public_words().len(), PUBLIC_WORDS);
        assert_eq!(padded_template().len(), BLOCKS * 64);
        // all public bytes are in rows that take a message word
        for word in public_words() {
            assert!(message_row(word) % BLOCK_ROWS < 16);
        }
        assert_eq!(P_LIMBS[0], 0xff);
        assert_eq!(P_LIMBS[31], 0xff);
        assert_eq!(P_LIMBS[12], 0x00);
        assert_eq!(N_LIMBS[0], 0x51);
    }
}

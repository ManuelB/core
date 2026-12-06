//! Parameters of the SHA-2 family and a word-level model of its compression function.
//!
//! The model computes exactly the values the trace of the STARK contains,
//! see [`crate::air`].

use anyhow::{Result, bail};
use sha2::Digest as _;

use crate::consts::{IV224, IV256, IV384, IV512, K256, K512};

/// Hash algorithm of the SHA-2 family.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HashAlg {
    /// SHA-224.
    Sha224,
    /// SHA-256.
    Sha256,
    /// SHA-384.
    Sha384,
    /// SHA-512.
    Sha512,
}

impl HashAlg {
    /// Stable ID of the algorithm used when serialising statements.
    pub fn id(self) -> u8 {
        match self {
            Self::Sha224 => 1,
            Self::Sha256 => 2,
            Self::Sha384 => 3,
            Self::Sha512 => 4,
        }
    }

    /// Returns the algorithm with the given [`Self::id`].
    pub fn from_id(id: u8) -> Result<Self> {
        Ok(match id {
            1 => Self::Sha224,
            2 => Self::Sha256,
            3 => Self::Sha384,
            4 => Self::Sha512,
            _ => bail!("Unknown hash algorithm {id}"),
        })
    }

    /// Length of the digest in bytes.
    pub fn digest_len(self) -> usize {
        match self {
            Self::Sha224 => 28,
            Self::Sha256 => 32,
            Self::Sha384 => 48,
            Self::Sha512 => 64,
        }
    }

    /// Hashes `data`.
    pub fn digest(self, data: &[u8]) -> Vec<u8> {
        match self {
            Self::Sha224 => sha2::Sha224::digest(data).to_vec(),
            Self::Sha256 => sha2::Sha256::digest(data).to_vec(),
            Self::Sha384 => sha2::Sha384::digest(data).to_vec(),
            Self::Sha512 => sha2::Sha512::digest(data).to_vec(),
        }
    }

    /// Size of a word in bits.
    pub(crate) fn word_bits(self) -> usize {
        match self {
            Self::Sha224 | Self::Sha256 => 32,
            Self::Sha384 | Self::Sha512 => 64,
        }
    }

    /// Number of rounds of the compression function.
    pub(crate) fn rounds(self) -> usize {
        match self {
            Self::Sha224 | Self::Sha256 => 64,
            Self::Sha384 | Self::Sha512 => 80,
        }
    }

    /// Length of a message block in bytes.
    pub(crate) fn block_len(self) -> usize {
        self.word_bits() * 2
    }

    /// Round constants.
    pub(crate) fn k(self) -> &'static [u64] {
        match self {
            Self::Sha224 | Self::Sha256 => &K256,
            Self::Sha384 | Self::Sha512 => &K512,
        }
    }

    /// Initial hash value.
    pub(crate) fn iv(self) -> [u64; 8] {
        match self {
            Self::Sha224 => IV224,
            Self::Sha256 => IV256,
            Self::Sha384 => IV384,
            Self::Sha512 => IV512,
        }
    }

    /// Rotations of the function Σ0 applied to `a`.
    pub(crate) fn big_sigma0(self) -> [usize; 3] {
        match self.word_bits() {
            32 => [2, 13, 22],
            _ => [28, 34, 39],
        }
    }

    /// Rotations of the function Σ1 applied to `e`.
    pub(crate) fn big_sigma1(self) -> [usize; 3] {
        match self.word_bits() {
            32 => [6, 11, 25],
            _ => [14, 18, 41],
        }
    }

    /// The two rotations and the shift of the function σ0 of the message schedule.
    pub(crate) fn small_sigma0(self) -> [usize; 3] {
        match self.word_bits() {
            32 => [7, 18, 3],
            _ => [1, 8, 7],
        }
    }

    /// The two rotations and the shift of the function σ1 of the message schedule.
    pub(crate) fn small_sigma1(self) -> [usize; 3] {
        match self.word_bits() {
            32 => [17, 19, 10],
            _ => [19, 61, 6],
        }
    }

    /// Number of blocks of a padded message of `len` bytes.
    pub(crate) fn num_blocks(self, len: usize) -> usize {
        // 0x80, then the length in bits as two words.
        (len + 1 + self.block_len() / 8).div_ceil(self.block_len())
    }

    /// Returns the bytes appended to a message of `len` bytes.
    pub(crate) fn padding(self, len: usize) -> Vec<u8> {
        let total = self.num_blocks(len) * self.block_len();
        let mut padding = vec![0u8; total - len];
        padding[0] = 0x80;
        // The length in bits takes two words.
        let len_field = self.block_len() / 8;
        let bits = (len as u128) * 8;
        let end = padding.len();
        padding[end - len_field..].copy_from_slice(&bits.to_be_bytes()[16 - len_field..]);
        padding
    }

    fn mask(self) -> u64 {
        if self.word_bits() == 32 {
            0xffff_ffff
        } else {
            u64::MAX
        }
    }

    pub(crate) fn rotr(self, x: u64, n: usize) -> u64 {
        let w = self.word_bits();
        ((x >> n) | (x << (w - n))) & self.mask()
    }

    pub(crate) fn sigma(self, x: u64, rotations: [usize; 3]) -> u64 {
        self.rotr(x, rotations[0]) ^ self.rotr(x, rotations[1]) ^ self.rotr(x, rotations[2])
    }

    pub(crate) fn small_sigma(self, x: u64, params: [usize; 3]) -> u64 {
        self.rotr(x, params[0]) ^ self.rotr(x, params[1]) ^ (x >> params[2])
    }
}

/// Values of one round of the compression function, i.e. of one row of the trace.
#[derive(Debug, Clone)]
pub(crate) struct Round {
    /// The 16 words of the message schedule the round starts with;
    /// the first one is the word used by this round.
    pub window: [u64; 16],

    /// Working variables `a` to `h` before the round.
    pub state: [u64; 8],

    /// Hash value before the block.
    pub chaining: [u64; 8],

    /// Carries of the additions of the transition to the next row,
    /// each as one carry per 16-bit limb:
    /// for `a`, for `e`, for the new word of the message schedule
    /// and for the variables `b`, `c`, `d`, `f`, `g`, `h`.
    pub carry_a: Vec<u64>,
    pub carry_e: Vec<u64>,
    pub carry_w: Vec<u64>,
    pub carry_x: [Vec<u64>; 6],
}

/// Adds the words limb by limb, returns the sum modulo the word size
/// and the carry out of each 16-bit limb.
fn add_limbs(alg: HashAlg, terms: &[u64]) -> (u64, Vec<u64>) {
    let limbs = alg.word_bits() / 16;
    let mut out = 0u64;
    let mut carry = 0u64;
    let mut carries = Vec::with_capacity(limbs);
    for limb in 0..limbs {
        let sum: u64 = terms
            .iter()
            .map(|term| (term >> (16 * limb)) & 0xffff)
            .sum::<u64>()
            + carry;
        out |= (sum & 0xffff) << (16 * limb);
        carry = sum >> 16;
        carries.push(carry);
    }
    (out, carries)
}

/// Index of the working variables that are copies of their predecessor: `b`, `c`, `d`, `f`, `g`, `h`.
pub(crate) const COPIED: [usize; 6] = [1, 2, 3, 5, 6, 7];

/// Computes the rounds of hashing `blocks` blocks of the padded message,
/// continuing with blocks of zeros until `num_rounds` rounds are computed.
///
/// Returns the rounds and the digest state after the blocks of the message.
pub(crate) fn rounds(
    alg: HashAlg,
    padded: &[u8],
    num_rounds: usize,
) -> (Vec<Round>, Option<[u64; 8]>) {
    let word_len = alg.word_bits() / 8;
    let block_len = alg.block_len();
    let rounds_per_block = alg.rounds();
    let num_blocks = padded.len() / block_len;
    let k = alg.k();

    let mut out = Vec::with_capacity(num_rounds);
    let mut chaining = alg.iv();
    let mut digest = None;
    let mut block = 0;
    while out.len() < num_rounds {
        if block == num_blocks {
            digest = Some(chaining);
        }
        // Message schedule; the words after the last round are not used by SHA-2,
        // but appear in the last windows.
        let mut schedule = vec![0u64; rounds_per_block + 16];
        let mut carries_w = vec![Vec::new(); rounds_per_block];
        if block < num_blocks {
            let bytes = &padded[block * block_len..(block + 1) * block_len];
            for (word, chunk) in schedule.iter_mut().zip(bytes.chunks(word_len)) {
                *word = chunk
                    .iter()
                    .fold(0u64, |acc, byte| (acc << 8) | *byte as u64);
            }
        }
        for t in 0..rounds_per_block {
            let (word, carries) = add_limbs(
                alg,
                &[
                    alg.small_sigma(schedule[t + 14], alg.small_sigma1()),
                    schedule[t + 9],
                    alg.small_sigma(schedule[t + 1], alg.small_sigma0()),
                    schedule[t],
                ],
            );
            schedule[t + 16] = word;
            carries_w[t] = carries;
        }

        let mut state = chaining;
        for t in 0..rounds_per_block {
            if out.len() == num_rounds {
                break;
            }
            let last = t == rounds_per_block - 1;
            let [a, b, c, _d, e, f, g, h] = state;
            let s1 = alg.sigma(e, alg.big_sigma1());
            let ch = (e & f) ^ (!e & g & alg.mask());
            let s0 = alg.sigma(a, alg.big_sigma0());
            let maj = (a & b) ^ (a & c) ^ (b & c);

            // After the last round, the hash value before the block is added.
            let mut terms_a = vec![h, s1, ch, k[t], schedule[t], s0, maj];
            let mut terms_e = vec![state[3], h, s1, ch, k[t], schedule[t]];
            if last {
                terms_a.push(chaining[0]);
                terms_e.push(chaining[4]);
            }
            let (new_a, carry_a) = add_limbs(alg, &terms_a);
            let (new_e, carry_e) = add_limbs(alg, &terms_e);
            let mut next = [new_a, 0, 0, 0, new_e, 0, 0, 0];
            let mut carry_x: [Vec<u64>; 6] = Default::default();
            for (carries, dst) in carry_x.iter_mut().zip(COPIED) {
                let mut terms = vec![state[dst - 1]];
                if last {
                    terms.push(chaining[dst]);
                }
                (next[dst], *carries) = add_limbs(alg, &terms);
            }

            out.push(Round {
                window: schedule[t..t + 16].try_into().expect("16 words"),
                state,
                chaining,
                carry_a,
                carry_e,
                carry_w: carries_w[t].clone(),
                carry_x,
            });
            state = next;
        }
        chaining = state;
        block += 1;
    }
    (out, digest)
}

/// Serialises the first `len` bytes of the digest state.
pub(crate) fn digest_bytes(alg: HashAlg, state: &[u64; 8]) -> Vec<u8> {
    let word_len = alg.word_bits() / 8;
    let mut bytes = Vec::new();
    for word in state {
        bytes.extend_from_slice(&word.to_be_bytes()[8 - word_len..]);
    }
    bytes.truncate(alg.digest_len());
    bytes
}

#[cfg(test)]
mod tests {
    use super::*;

    const ALGS: [HashAlg; 4] = [
        HashAlg::Sha224,
        HashAlg::Sha256,
        HashAlg::Sha384,
        HashAlg::Sha512,
    ];

    #[test]
    fn test_model_matches_sha2() {
        for alg in ALGS {
            for len in [
                0, 1, 55, 56, 63, 64, 93, 111, 112, 119, 120, 127, 128, 300, 1000,
            ] {
                let msg: Vec<u8> = (0..len).map(|i| (i * 7 + 3) as u8).collect();
                let mut padded = msg.clone();
                padded.extend(alg.padding(len));
                assert_eq!(padded.len() % alg.block_len(), 0);
                assert_eq!(padded.len() / alg.block_len(), alg.num_blocks(len));
                let num_rounds = alg.num_blocks(len) * alg.rounds() + 1;
                let (rounds, digest) = rounds(alg, &padded, num_rounds);
                assert_eq!(rounds.len(), num_rounds);
                assert_eq!(
                    digest_bytes(alg, &digest.unwrap()),
                    alg.digest(&msg),
                    "{alg:?} {len}"
                );
                // The row after the last block starts with the digest.
                assert_eq!(rounds.last().unwrap().state, digest.unwrap());
            }
        }
    }
}

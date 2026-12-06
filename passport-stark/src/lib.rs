//! Zero-knowledge STARK about two linked SHA-2 hashes.
//!
//! A proof shows that the prover knows two messages, "outer" and "inner", such that
//!
//! - the hash of the outer message is the digest given in the [`Statement`],
//! - the outer message contains the hash of the inner message at a given offset,
//! - some bytes of both messages have the values given in the statement.
//!
//! Nothing else about the messages is revealed.
//!
//! This is what is needed to disclose a few bytes of a data group of an electronic passport:
//! the passport contains a signed "security object" listing the hashes of its data groups.
//! With the security object as outer message and a data group as inner message,
//! the digest of the outer message is what the issuer signed.
//! Verifying that signature is not part of the proof.
//!
//! The proof is a STARK: its soundness relies on hash functions only (Keccak),
//! there is no trusted setup. Zero-knowledge is achieved by the hiding variant of FRI
//! of [Plonky3](https://github.com/Plonky3/Plonky3), which blinds the trace by random rows
//! and random codewords and salts the leaves of the Merkle trees.
//!
//! The statement is hashed into the Fiat-Shamir transcript: a proof is valid
//! for exactly one statement, including [`Statement::context`],
//! which binds the proof to an application-defined purpose.

mod air;
mod consts;
mod sha2;

use anyhow::{Context as _, Result, bail, ensure};
use p3_challenger::{HashChallenger, SerializingChallenger32};
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_fri::{FriParameters, HidingFriPcs};
use p3_keccak::{Keccak256Hash, KeccakF};
use p3_koala_bear::KoalaBear;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_symmetric::{CompressionFunctionFromHasher, PaddingFreeSponge, SerializingHasher};
use p3_uni_stark::{Proof, StarkConfig};
use rand::SeedableRng;
use rand::rngs::{StdRng, SysRng};

use crate::air::LinkedHashAir;
pub use crate::sha2::HashAlg;

/// Version of the proof system: AIR, parameters and serialisation.
///
/// Part of the transcript, so that proofs of other versions are rejected.
pub const VERSION: u8 = 1;

/// Maximum accepted size of a proof in bytes.
pub const MAX_PROOF_LEN: usize = 2 * 1024 * 1024;

/// Field of the trace.
pub(crate) type Val = KoalaBear;

/// Field of the challenges, about 124 bits.
type Challenge = BinomialExtensionField<Val, 4>;

type ByteHash = Keccak256Hash;
type U64Hash = PaddingFreeSponge<KeccakF, 25, 17, 4>;
type FieldHash = SerializingHasher<U64Hash>;
type Compress = CompressionFunctionFromHasher<U64Hash, 2, 4>;
type ValMmcs = MerkleTreeHidingMmcs<
    [Val; p3_keccak::VECTOR_LEN],
    [u64; p3_keccak::VECTOR_LEN],
    FieldHash,
    Compress,
    StdRng,
    2,
    4,
    4,
>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Challenger = SerializingChallenger32<Val, HashChallenger<u8, ByteHash, 32>>;
type Dft = Radix2DitParallel<Val>;
type Pcs = HidingFriPcs<Val, Dft, ValMmcs, ChallengeMmcs, StdRng>;
type Config = StarkConfig<Pcs, Challenge, Challenger>;

/// Rate of the Reed-Solomon code is 1/8.
const LOG_BLOWUP: usize = 3;

/// Number of FRI queries.
const NUM_QUERIES: usize = 60;

/// Proof-of-work bits before the queries are drawn.
const QUERY_POW_BITS: usize = 16;

/// Number of random codewords added to each commitment, at least the degree of [`Challenge`].
const NUM_RANDOM_CODEWORDS: usize = 4;

/// What a proof proves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Statement {
    /// Hash algorithm of the outer message.
    pub outer_alg: HashAlg,

    /// Length of the outer message in bytes.
    pub outer_len: u32,

    /// Hash of the outer message.
    pub outer_digest: Vec<u8>,

    /// Positions and values of disclosed bytes of the outer message.
    pub outer_fixed: Vec<(u32, u8)>,

    /// Hash algorithm of the inner message.
    pub inner_alg: HashAlg,

    /// Length of the inner message in bytes.
    pub inner_len: u32,

    /// Positions and values of disclosed bytes of the inner message.
    pub inner_fixed: Vec<(u32, u8)>,

    /// Offset of the hash of the inner message in the outer message.
    pub link_offset: u32,

    /// What the proof is made for, e.g. a hash of the key it certifies.
    /// The proof is not valid in another context.
    pub context: Vec<u8>,
}

impl Statement {
    /// Unambiguous serialisation of the statement the Fiat-Shamir transcript starts with.
    fn transcript_seed(&self) -> Vec<u8> {
        let mut seed = b"deltachat-passport-stark".to_vec();
        seed.push(VERSION);
        for params in [
            LOG_BLOWUP,
            NUM_QUERIES,
            QUERY_POW_BITS,
            NUM_RANDOM_CODEWORDS,
        ] {
            seed.extend_from_slice(&(params as u32).to_be_bytes());
        }
        let mut bytes = |bytes: &[u8]| {
            seed.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
            seed.extend_from_slice(bytes);
        };
        let fixed = |fixed: &[(u32, u8)]| -> Vec<u8> {
            let mut sorted = fixed.to_vec();
            sorted.sort_unstable();
            sorted
                .iter()
                .flat_map(|(pos, byte)| {
                    let mut entry = pos.to_be_bytes().to_vec();
                    entry.push(*byte);
                    entry
                })
                .collect()
        };
        bytes(&[self.outer_alg.id()]);
        bytes(&self.outer_len.to_be_bytes());
        bytes(&self.outer_digest);
        bytes(&fixed(&self.outer_fixed));
        bytes(&[self.inner_alg.id()]);
        bytes(&self.inner_len.to_be_bytes());
        bytes(&fixed(&self.inner_fixed));
        bytes(&self.link_offset.to_be_bytes());
        bytes(&self.context);
        seed
    }

    /// Returns whether the messages satisfy the statement.
    fn check(&self, outer: &[u8], inner: &[u8]) -> Result<()> {
        ensure!(
            outer.len() == self.outer_len as usize && inner.len() == self.inner_len as usize,
            "Messages do not have the stated lengths"
        );
        ensure!(
            self.outer_alg.digest(outer) == self.outer_digest,
            "Outer message does not have the stated hash"
        );
        let offset = self.link_offset as usize;
        let inner_digest = self.inner_alg.digest(inner);
        ensure!(
            outer.get(offset..offset + inner_digest.len()) == Some(inner_digest.as_slice()),
            "Outer message does not contain the hash of the inner message at the stated offset"
        );
        for (message, fixed) in [(outer, &self.outer_fixed), (inner, &self.inner_fixed)] {
            for (pos, byte) in fixed {
                ensure!(
                    message.get(*pos as usize) == Some(byte),
                    "Message does not have the disclosed bytes"
                );
            }
        }
        Ok(())
    }
}

/// Parameters of the low-degree test.
fn fri_parameters<M>(mmcs: M) -> FriParameters<M> {
    FriParameters {
        log_blowup: LOG_BLOWUP,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: NUM_QUERIES,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: QUERY_POW_BITS,
        mmcs,
    }
}

/// Creates the configuration of the proof system.
///
/// `rng` is the source of the randomness hiding the witness;
/// the verifier does not use it.
fn config(statement: &Statement, mut rng: StdRng) -> Config {
    let byte_hash = ByteHash {};
    let u64_hash = U64Hash::new(KeccakF {});
    let field_hash = FieldHash::new(u64_hash);
    let compress = Compress::new(u64_hash);
    let val_mmcs = ValMmcs::new(field_hash, compress, 0, StdRng::from_rng(&mut rng));
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let pcs = Pcs::new(
        Dft::default(),
        val_mmcs,
        fri_parameters(challenge_mmcs),
        NUM_RANDOM_CODEWORDS,
        rng,
    );
    let challenger = Challenger::from_hasher(statement.transcript_seed(), byte_hash);
    Config::new(pcs, challenger)
}

/// Proves that the messages satisfy the statement.
///
/// Fails if they do not.
pub fn prove(statement: &Statement, outer: &[u8], inner: &[u8]) -> Result<Vec<u8>> {
    let air = LinkedHashAir::new(statement)?;
    statement.check(outer, inner)?;
    let trace = air.trace(outer, inner);
    let rng = StdRng::try_from_rng(&mut SysRng).context("No randomness available")?;
    let config = config(statement, rng);
    let proof = p3_uni_stark::prove(&config, &air, trace, &[])
        .map_err(|err| anyhow::anyhow!("Cannot create proof: {err:?}"))?;
    let proof = postcard::to_allocvec(&proof).context("Cannot serialise proof")?;
    // Better fail here than hand out a proof nobody accepts.
    verify(statement, &proof).context("Created proof is not valid")?;
    Ok(proof)
}

/// Verifies a proof created by [`prove`] for the statement.
pub fn verify(statement: &Statement, proof: &[u8]) -> Result<()> {
    ensure!(proof.len() <= MAX_PROOF_LEN, "Proof is too large");
    let air = LinkedHashAir::new(statement)?;
    let (proof, rest): (Proof<Config>, &[u8]) =
        postcard::take_from_bytes(proof).context("Cannot parse proof")?;
    ensure!(rest.is_empty(), "Trailing data after proof");
    // The verifier draws no randomness.
    let config = config(statement, StdRng::seed_from_u64(0));
    if let Err(err) = p3_uni_stark::verify(&config, &air, &proof, &[]) {
        bail!("Proof is not valid: {err:?}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use p3_air::{BaseAir, check_all_constraints, check_constraints};
    use p3_field::PrimeCharacteristicRing;
    use p3_field::coset::TwoAdicMultiplicativeCoset;
    use p3_uni_stark::{AirLayout, OpeningShape, StarkSecurityParams};
    use rand::RngExt;

    use super::*;

    /// Returns a statement and messages satisfying it,
    /// similar to the security object and the first data group of a passport.
    fn example(
        outer_alg: HashAlg,
        inner_alg: HashAlg,
        outer_len: usize,
    ) -> (Statement, Vec<u8>, Vec<u8>) {
        let inner: Vec<u8> = (0..93u32).map(|i| (i * 13 + 5) as u8).collect();
        let link_offset = 37;
        let mut outer: Vec<u8> = (0..outer_len as u32).map(|i| (i * 31 + 7) as u8).collect();
        let inner_digest = inner_alg.digest(&inner);
        outer[link_offset..link_offset + inner_digest.len()].copy_from_slice(&inner_digest);
        let statement = Statement {
            outer_alg,
            outer_len: outer_len as u32,
            outer_digest: outer_alg.digest(&outer),
            outer_fixed: (30..37).map(|pos| (pos as u32, outer[pos])).collect(),
            inner_alg,
            inner_len: inner.len() as u32,
            inner_fixed: (0..49)
                .chain(70..74)
                .map(|pos| (pos as u32, inner[pos]))
                .collect(),
            link_offset: link_offset as u32,
            context: b"test".to_vec(),
        };
        (statement, outer, inner)
    }

    #[test]
    fn test_constraints_hold() {
        for (outer_alg, inner_alg, outer_len) in [
            (HashAlg::Sha256, HashAlg::Sha256, 200),
            (HashAlg::Sha224, HashAlg::Sha224, 120),
            (HashAlg::Sha512, HashAlg::Sha512, 500),
            (HashAlg::Sha384, HashAlg::Sha384, 300),
            (HashAlg::Sha512, HashAlg::Sha256, 111),
            (HashAlg::Sha256, HashAlg::Sha512, 119),
            (HashAlg::Sha256, HashAlg::Sha384, 1300),
        ] {
            let (statement, outer, inner) = example(outer_alg, inner_alg, outer_len);
            statement.check(&outer, &inner).unwrap();
            let air = LinkedHashAir::new(&statement).unwrap();
            let trace = air.trace(&outer, &inner);
            // Panics if a constraint does not hold.
            check_constraints(&air, &trace, &[]);
        }
    }

    #[test]
    fn test_prove_and_verify() {
        let (statement, outer, inner) = example(HashAlg::Sha256, HashAlg::Sha256, 250);
        let start = std::time::Instant::now();
        let proof = prove(&statement, &outer, &inner).unwrap();
        println!("proof: {} bytes in {:?}", proof.len(), start.elapsed());
        let start = std::time::Instant::now();
        verify(&statement, &proof).unwrap();
        println!("verified in {:?}", start.elapsed());

        // The proof is valid for this statement only.
        let mut other = statement.clone();
        other.context = b"other".to_vec();
        assert!(verify(&other, &proof).is_err());
        let mut other = statement.clone();
        other.inner_fixed[7].1 ^= 1;
        assert!(verify(&other, &proof).is_err());
        let mut other = statement.clone();
        other.inner_fixed.pop();
        assert!(verify(&other, &proof).is_err());
        let mut other = statement.clone();
        other.outer_digest[0] ^= 1;
        assert!(verify(&other, &proof).is_err());
        let mut other = statement.clone();
        other.link_offset += 1;
        assert!(verify(&other, &proof).is_err());
    }

    /// Returns whether the trace for the messages satisfies the constraints of the statement.
    fn holds(statement: &Statement, outer: &[u8], inner: &[u8]) -> bool {
        let air = LinkedHashAir::new(statement).unwrap();
        let trace = air.trace(outer, inner);
        check_all_constraints(&air, &trace, &[], Some(1)).is_ok()
    }

    #[test]
    fn test_false_statements_violate_constraints() {
        for (outer_alg, inner_alg) in [
            (HashAlg::Sha256, HashAlg::Sha256),
            (HashAlg::Sha512, HashAlg::Sha384),
        ] {
            let (statement, outer, inner) = example(outer_alg, inner_alg, 250);
            assert!(holds(&statement, &outer, &inner));

            // Another outer message, e.g. a security object nobody signed.
            for pos in [0, 100, 249] {
                let mut other = outer.clone();
                other[pos] ^= 0x10;
                assert!(!holds(&statement, &other, &inner));
            }
            // Another inner message, e.g. a data group with another name.
            for pos in [0, 10, 60, 92] {
                let mut other = inner.clone();
                other[pos] ^= 1;
                assert!(!holds(&statement, &outer, &other));
            }
            // The hash of the inner message is somewhere else.
            let mut other = statement.clone();
            other.link_offset += 1;
            assert!(!holds(&other, &outer, &inner));
            // A disclosed byte has another value.
            let mut other = statement.clone();
            other.inner_fixed[3].1 ^= 0x80;
            assert!(!holds(&other, &outer, &inner));
            let mut other = statement.clone();
            other.outer_fixed[0].1 ^= 1;
            assert!(!holds(&other, &outer, &inner));
            // Another digest.
            let mut other = statement.clone();
            let last = other.outer_digest.len() - 1;
            other.outer_digest[last] ^= 1;
            assert!(!holds(&other, &outer, &inner));
            // Other lengths: the padding does not fit.
            let mut other = statement.clone();
            other.outer_len += 1;
            let mut longer = outer.clone();
            longer.push(0x80);
            assert!(!holds(&other, &longer, &inner));
            let mut other = statement.clone();
            other.inner_len -= 1;
            other.inner_fixed.retain(|(pos, _)| *pos < other.inner_len);
            assert!(!holds(&other, &outer, &inner[..inner.len() - 1]));
        }
    }

    /// Every cell of the trace is constrained: changing any cell,
    /// except in the last row, violates a constraint.
    #[test]
    fn test_changed_cells_violate_constraints() {
        let mut rng = StdRng::seed_from_u64(7);
        for (outer_alg, inner_alg) in [
            (HashAlg::Sha256, HashAlg::Sha256),
            (HashAlg::Sha384, HashAlg::Sha512),
        ] {
            let (statement, outer, inner) = example(outer_alg, inner_alg, 150);
            let air = LinkedHashAir::new(&statement).unwrap();
            let trace = air.trace(&outer, &inner);
            let width = BaseAir::<Val>::width(&air);
            let height = trace.values.len() / width;
            for _ in 0..300 {
                let row = rng.random_range(0..height - 1);
                let column = rng.random_range(0..width);
                let mut changed = trace.clone();
                changed.values[row * width + column] += Val::ONE;
                assert!(
                    !check_all_constraints(&air, &changed, &[], Some(1)).is_ok(),
                    "cell {row}/{column} of {width} is not constrained"
                );
            }
        }
    }

    #[test]
    fn test_invalid_statements_are_rejected() {
        let (statement, outer, inner) = example(HashAlg::Sha256, HashAlg::Sha256, 250);
        let mut other = statement.clone();
        other.outer_digest.pop();
        assert!(LinkedHashAir::new(&other).is_err());
        let mut other = statement.clone();
        other.link_offset = 250 - 31;
        assert!(LinkedHashAir::new(&other).is_err());
        let mut other = statement.clone();
        other.link_offset = u32::MAX;
        assert!(LinkedHashAir::new(&other).is_err());
        let mut other = statement.clone();
        other.outer_len = 1 << 30;
        assert!(LinkedHashAir::new(&other).is_err());
        let mut other = statement.clone();
        other.inner_len = 1 << 20;
        assert!(LinkedHashAir::new(&other).is_err());
        // A disclosed byte inside the hash of the inner message, outside of a message or twice.
        let mut other = statement.clone();
        other.outer_fixed.push((other.link_offset + 3, 0));
        assert!(LinkedHashAir::new(&other).is_err());
        let mut other = statement.clone();
        other.inner_fixed.push((93, 0));
        assert!(LinkedHashAir::new(&other).is_err());
        let mut other = statement.clone();
        other.inner_fixed.push(other.inner_fixed[0]);
        assert!(LinkedHashAir::new(&other).is_err());

        // The prover refuses to prove what is not true.
        let mut other = outer.clone();
        other[5] ^= 1;
        assert!(prove(&statement, &other, &inner).is_err());
        assert!(prove(&statement, &outer, &inner[1..]).is_err());
    }

    /// Damaged proofs are rejected without panicking.
    #[test]
    fn test_damaged_proofs_are_rejected() {
        let (statement, outer, inner) = example(HashAlg::Sha256, HashAlg::Sha256, 250);
        let proof = prove(&statement, &outer, &inner).unwrap();
        let mut rng = StdRng::seed_from_u64(11);

        assert!(verify(&statement, &[]).is_err());
        assert!(verify(&statement, &vec![0xff; 100_000]).is_err());
        assert!(verify(&statement, &vec![0; MAX_PROOF_LEN + 1]).is_err());
        let mut longer = proof.clone();
        longer.push(0);
        assert!(verify(&statement, &longer).is_err());
        for len in [1, 10, 100, 1000, proof.len() / 2, proof.len() - 1] {
            assert!(verify(&statement, &proof[..len]).is_err());
        }
        // The start of the proof contains the commitments, sizes and lengths.
        for i in 0..400 {
            let pos = if i < 200 {
                rng.random_range(0..300)
            } else {
                rng.random_range(0..proof.len())
            };
            let mut damaged = proof.clone();
            damaged[pos] ^= 1 << rng.random_range(0..8);
            assert!(verify(&statement, &damaged).is_err(), "byte {pos}");
        }
        verify(&statement, &proof).unwrap();
    }

    /// Two proofs of the same statement differ: they are randomised.
    #[test]
    fn test_proofs_are_randomised() {
        let (statement, outer, inner) = example(HashAlg::Sha256, HashAlg::Sha256, 250);
        let proof1 = prove(&statement, &outer, &inner).unwrap();
        let proof2 = prove(&statement, &outer, &inner).unwrap();
        assert_ne!(proof1, proof2);
        assert_ne!(proof1[..64], proof2[..64]);
    }

    #[test]
    fn test_mixed_algorithms() {
        for (outer_alg, inner_alg, outer_len) in [
            (HashAlg::Sha512, HashAlg::Sha512, 700),
            (HashAlg::Sha384, HashAlg::Sha256, 300),
            (HashAlg::Sha224, HashAlg::Sha512, 180),
        ] {
            let (statement, outer, inner) = example(outer_alg, inner_alg, outer_len);
            let start = std::time::Instant::now();
            let proof = prove(&statement, &outer, &inner).unwrap();
            println!(
                "{outer_alg:?}/{inner_alg:?}: {} bytes in {:?}",
                proof.len(),
                start.elapsed()
            );
            verify(&statement, &proof).unwrap();
        }
    }

    /// Prints the security level of the parameters, run with `--nocapture`.
    #[test]
    fn test_security_level() {
        for (outer_alg, outer_len) in [(HashAlg::Sha256, 250), (HashAlg::Sha512, 1300)] {
            let (statement, outer, inner) = example(outer_alg, outer_alg, outer_len);
            let air = LinkedHashAir::new(&statement).unwrap();
            let proof = prove(&statement, &outer, &inner).unwrap();
            let proof: Proof<Config> = postcard::from_bytes(&proof).unwrap();
            let fri = fri_parameters(());
            let log_height = proof.degree_bits - 1;
            let params = StarkSecurityParams::from_air::<Val, Challenge, _>(
                fri.security_regime(),
                &air,
                AirLayout::from_air::<Val>(&air),
                TwoAdicMultiplicativeCoset::new(Val::ONE, log_height).unwrap(),
                124,
                // Keccak-256.
                128,
                2,
                OpeningShape::hiding(NUM_RANDOM_CODEWORDS),
                fri.grinding_sites(),
            );
            let proven = proof.proven_security(&params);
            println!(
                "{outer_alg:?}: width {} height 2^{log_height} constraints {}, \
                 security: proven {} bits (unique decoding {}, list decoding {}), \
                 conjectured {} bits, legacy conjecture {} bits",
                BaseAir::<Val>::width(&air),
                params.num_constraints,
                proven.security_bits(),
                proven.unique_decoding_bits,
                proven.list_decoding_bits,
                proof.conjectured_security(&params).security_bits,
                proof.legacy_security(&params).security_bits,
            );
        }
    }
}

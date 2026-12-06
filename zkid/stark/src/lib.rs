//! STARK with a circuit of its own: proves that the holder of an OpenPGP key has a barcode
//! of a Virginia driver's license or ID card that is signed by the Virginia DMV,
//! and discloses only the name and the expiration date of the card.
//!
//! The proof is zero-knowledge: all other data of the barcode (address, date of birth,
//! customer number, the signature itself) stay hidden.

#![allow(clippy::needless_range_loop)] // the circuit is all about indices

pub mod air;
pub mod curve;
pub mod schedule;
pub mod witness;

use p3_baby_bear::{default_babybear_poseidon2_16, BabyBear, Poseidon2BabyBear};
use p3_challenger::DuplexChallenger;
use p3_commit::ExtensionMmcs;
use p3_dft::Radix2DitParallel;
use p3_field::extension::BinomialExtensionField;
use p3_field::{Field, PrimeCharacteristicRing};
use p3_fri::{FriParameters, HidingFriPcs};
use p3_matrix::dense::RowMajorMatrix;
use p3_merkle_tree::MerkleTreeHidingMmcs;
use p3_symmetric::{PaddingFreeSponge, TruncatedPermutation};
use p3_uni_stark::{
    prove_with_preprocessed, setup_preprocessed, verify_with_preprocessed, PreprocessedProverData,
    PreprocessedVerifierKey, Proof, StarkConfig,
};
use rand::rngs::StdRng;
use rand::SeedableRng;
use zkid_statement::{claim_from_fields, layout, signed_barcode, Claim};

use crate::air::LicenseAir;
use crate::schedule::{LOG_ROWS, WIDTH};

type Val = BabyBear;
type Challenge = BinomialExtensionField<Val, 4>;
type Perm = Poseidon2BabyBear<16>;
type MyHash = PaddingFreeSponge<Perm, 16, 8, 8>;
type MyCompress = TruncatedPermutation<Perm, 2, 8, 16>;
type ValMmcs = MerkleTreeHidingMmcs<
    <Val as Field>::Packing,
    <Val as Field>::Packing,
    MyHash,
    MyCompress,
    StdRng,
    2,
    8,
    4,
>;
type ChallengeMmcs = ExtensionMmcs<Val, Challenge, ValMmcs>;
type Dft = Radix2DitParallel<Val>;
type Challenger = DuplexChallenger<Val, Perm, 16, 8>;
type Pcs = HidingFriPcs<Val, Dft, ValMmcs, ChallengeMmcs, StdRng>;
type Config = StarkConfig<Pcs, Challenge, Challenger>;

/// Blowup of the low-degree extension: the constraints have degree 4.
const LOG_BLOWUP: usize = 2;
/// Queries of FRI. With the proof of work, this gives 100 bits of conjectured security.
const NUM_QUERIES: usize = 42;
const PROOF_OF_WORK_BITS: usize = 16;

const MAGIC: &[u8; 4] = b"zkid";
/// Version 1 was the proof of the zkVM.
const FORMAT_VERSION: u8 = 2;
/// Proofs larger than this are rejected without looking at them.
pub const MAX_PROOF_LEN: usize = 1 << 20;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// The barcode cannot be used, see [`zkid_statement::Error`].
    Barcode(zkid_statement::Error),
    /// The proof is not well-formed.
    Malformed,
    /// The proof is not valid.
    Invalid,
    /// Creating the proof failed.
    Prover,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Error::Barcode(err) => write!(f, "{err}"),
            Error::Malformed => write!(f, "the proof is malformed"),
            Error::Invalid => write!(f, "the proof is not valid"),
            Error::Prover => write!(f, "creating the proof failed"),
        }
    }
}

impl std::error::Error for Error {}

fn config(seed: [u8; 32]) -> Config {
    let perm = default_babybear_poseidon2_16();
    let hash = MyHash::new(perm.clone());
    let compress = MyCompress::new(perm.clone());
    let mut seeds = StdRng::from_seed(seed);
    let val_mmcs = ValMmcs::new(hash, compress, 0, StdRng::from_rng(&mut seeds));
    let challenge_mmcs = ChallengeMmcs::new(val_mmcs.clone());
    let fri_params = FriParameters {
        log_blowup: LOG_BLOWUP,
        log_final_poly_len: 0,
        max_log_arity: 1,
        num_queries: NUM_QUERIES,
        batch_proof_of_work_bits: 0,
        commit_proof_of_work_bits: 0,
        query_proof_of_work_bits: PROOF_OF_WORK_BITS,
        mmcs: challenge_mmcs,
    };
    let pcs = Pcs::new(
        Dft::default(),
        val_mmcs,
        fri_params,
        4,
        StdRng::from_rng(&mut seeds),
    );
    Config::new(pcs, Challenger::new(perm))
}

/// The commitment to the preprocessed trace, i.e. to the program of the circuit.
///
/// The preprocessed trace is public, so the randomness for its commitment is fixed:
/// prover and verifier must get the same commitment.
fn setup() -> Result<
    (
        PreprocessedProverData<Config>,
        PreprocessedVerifierKey<Config>,
    ),
    Error,
> {
    let config = config(*b"zkid: the preprocessed is public");
    setup_preprocessed(&config, &LicenseAir, LOG_ROWS)
        .map_err(|_| Error::Prover)?
        .ok_or(Error::Prover)
}

fn field_elements(values: &[u32]) -> Vec<Val> {
    values.iter().map(|&value| Val::from_u32(value)).collect()
}

/// Creates a proof that the barcode is signed by the Virginia DMV, bound to the fingerprint.
///
/// Returns the proof and what it proves.
pub fn prove(barcode: &[u8], fingerprint: &[u8]) -> Result<(Vec<u8>, Claim), Error> {
    let signed = signed_barcode(barcode, fingerprint).map_err(Error::Barcode)?;
    let witness = witness::witness(&signed, fingerprint);

    // The randomness hides the barcode, it must not be predictable.
    let mut seed = [0u8; 32];
    getrandom::fill(&mut seed).map_err(|_| Error::Prover)?;
    let config = config(seed);
    let (prover_data, _key) = setup()?;

    let trace = RowMajorMatrix::new(field_elements(&witness.trace), WIDTH);
    let public_values = field_elements(&witness.public_values);
    let proof = prove_with_preprocessed(
        &config,
        &LicenseAir,
        trace,
        &public_values,
        Some(&prover_data),
    )
    .map_err(|_| Error::Prover)?;

    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    out.push(FORMAT_VERSION);
    out.push(fingerprint.len() as u8);
    out.extend_from_slice(fingerprint);
    out.extend_from_slice(&signed.message[layout::EXPIRES]);
    out.extend_from_slice(&signed.message[layout::FAMILY_NAME]);
    out.extend_from_slice(&signed.message[layout::GIVEN_NAME]);
    bincode::serialize_into(&mut out, &proof).map_err(|_| Error::Prover)?;
    Ok((out, signed.claim))
}

/// Returns the fingerprint the proof claims to be bound to, without verifying the proof.
pub fn fingerprint(proof: &[u8]) -> Option<&[u8]> {
    let rest = proof.strip_prefix(MAGIC)?.strip_prefix(&[FORMAT_VERSION])?;
    let (&len, rest) = rest.split_first()?;
    rest.get(..usize::from(len))
}

/// Verifies the proof and returns what it proves.
pub fn verify(proof: &[u8]) -> Result<Claim, Error> {
    use bincode::Options as _;

    if proof.len() > MAX_PROOF_LEN {
        return Err(Error::Malformed);
    }
    let mut rest = proof;
    let mut take = |len: usize| -> Result<&[u8], Error> {
        if rest.len() < len {
            return Err(Error::Malformed);
        }
        let (head, tail) = rest.split_at(len);
        rest = tail;
        Ok(head)
    };
    if take(4)? != MAGIC || take(1)? != [FORMAT_VERSION] {
        return Err(Error::Malformed);
    }
    let fingerprint_len = usize::from(take(1)?[0]);
    let fingerprint = take(fingerprint_len)?;
    let expires: &[u8; 8] = take(8)?.try_into().expect("length");
    let family_name: &[u8; 40] = take(40)?.try_into().expect("length");
    let given_name: &[u8; 40] = take(40)?.try_into().expect("length");
    // Rejects what cannot be on a card, e.g. a fingerprint of a wrong length.
    let claim = claim_from_fields(fingerprint, family_name, given_name, expires)
        .map_err(|_| Error::Malformed)?;

    let proof: Proof<Config> = bincode::DefaultOptions::new()
        .with_fixint_encoding()
        .with_limit(MAX_PROOF_LEN as u64)
        .deserialize(rest)
        .map_err(|_| Error::Malformed)?;

    let public_values = field_elements(&witness::public_values(
        family_name,
        given_name,
        expires,
        fingerprint,
    ));
    // Committing to the preprocessed trace is most of the work of the verifier.
    static KEY: std::sync::OnceLock<PreprocessedVerifierKey<Config>> = std::sync::OnceLock::new();
    let key = match KEY.get() {
        Some(key) => key,
        None => {
            let (_prover_data, key) = setup()?;
            KEY.get_or_init(|| key)
        }
    };
    // The verifier needs no randomness.
    let config = config([0u8; 32]);
    verify_with_preprocessed(&config, &LicenseAir, &proof, &public_values, Some(key))
        .map_err(|_| Error::Invalid)?;
    Ok(claim)
}

#[cfg(test)]
mod tests {
    use p3_air::check_constraints;

    use super::*;

    const SAMPLE_DL: &[u8] = include_bytes!("../../statement/test-data/va-sample-dl.bin");
    const SAMPLE_ID: &[u8] = include_bytes!("../../statement/test-data/va-sample-id.bin");
    const FINGERPRINT: [u8; 20] = [0x5a; 20];

    fn sample_witness(barcode: &[u8]) -> (RowMajorMatrix<Val>, Vec<Val>) {
        let signed = signed_barcode(barcode, &FINGERPRINT).unwrap();
        let witness = witness::witness(&signed, &FINGERPRINT);
        (
            RowMajorMatrix::new(field_elements(&witness.trace), WIDTH),
            field_elements(&witness.public_values),
        )
    }

    #[test]
    fn test_constraints_hold() {
        for barcode in [SAMPLE_DL, SAMPLE_ID] {
            let (trace, public_values) = sample_witness(barcode);
            check_constraints(&LicenseAir, &trace, &public_values);
        }
    }

    /// Changing any single cell of the trace must violate a constraint
    /// (checked for a sample of cells that are used).
    #[test]
    fn test_changed_cells_are_detected() {
        use crate::schedule::*;
        let (trace, public_values) = sample_witness(SAMPLE_DL);
        let cells = [
            (0, ST + 5),
            (17, WW + 15 * 32 + 3),
            (20, SC + 1),
            (100, HREG + 3),
            (ROW_DIGEST, ST + 9),
            (ROW_SI, NB + 7),
            (ROW_SINV, RS + 4),
            (ROW_U1, QB + 11),
            (ROW_U1, CB + 100),
            (ROW_U1, RZ + 2),
            (ROW_G + 1, RAX + 1),
            (ROW_G + 2, RL + 9),
            (ROW_G + 3, RC + 9),
            (ROW_G + 5, SR + 2),
            (ROW_G + 6, X + 3),
            (ROW_G + 7, Y + 30),
            (ROW_Q + 9, RAY + 31),
            (ROW_Q + 10, RR + 5),
            (ROW_FIX + 2, NB + 200),
            (ROW_XC, NB + 3),
            (ROW_XC, QB + 5),
            (ROW_RC, NB),
            (ROW_RC, RAX),
        ];
        for (row, column) in cells {
            let mut changed = trace.clone();
            let cell = &mut changed.values[row * WIDTH + column];
            *cell = if *cell == Val::ONE {
                Val::ZERO
            } else {
                Val::ONE
            };
            let public_values = public_values.clone();
            let result = std::panic::catch_unwind(move || {
                check_constraints(&LicenseAir, &changed, &public_values);
            });
            assert!(
                result.is_err(),
                "row {row}, column {column} is not constrained"
            );
        }
        // The selection of the table entry: the other entry is another point.
        let mut changed = trace.clone();
        let row = ROW_G + 4;
        let selected = (0..TABLE_ENTRIES)
            .position(|entry| changed.values[row * WIDTH + OH + entry] == Val::ONE)
            .unwrap();
        changed.values[row * WIDTH + OH + selected] = Val::ZERO;
        changed.values[row * WIDTH + OH + (selected + 1) % TABLE_ENTRIES] = Val::ONE;
        let result = std::panic::catch_unwind(move || {
            check_constraints(&LicenseAir, &changed, &public_values);
        });
        assert!(result.is_err());
    }

    /// A valid signature does not help for another name: there is no trace for it.
    #[test]
    fn test_no_trace_for_forged_barcode() {
        let mut signed = signed_barcode(SAMPLE_DL, &FINGERPRINT).unwrap();
        signed.message[layout::FAMILY_NAME.start] = b'X';
        let result = std::panic::catch_unwind(move || witness::witness(&signed, &FINGERPRINT));
        assert!(result.is_err());
    }

    #[test]
    fn test_prove_and_verify() {
        let start = std::time::Instant::now();
        let (proof, claim) = prove(SAMPLE_DL, &FINGERPRINT).unwrap();
        println!("proving: {:?}, {} bytes", start.elapsed(), proof.len());
        assert_eq!(claim.family_name, "REYES");
        assert_eq!(claim.given_name, "RICHARD");
        assert_eq!(claim.expires, "20310105");

        let start = std::time::Instant::now();
        assert_eq!(verify(&proof).unwrap(), claim);
        println!("verifying: {:?}", start.elapsed());

        // Another key, name or date: not what was proven.
        let header = 6;
        for pos in [header, header + 20, header + 28, header + 28 + 40] {
            let mut forged = proof.clone();
            forged[pos] = if forged[pos] == b'1' { b'2' } else { b'1' };
            assert_eq!(verify(&forged), Err(Error::Invalid), "byte {pos}");
        }
        assert_eq!(verify(&proof[..proof.len() - 1]), Err(Error::Malformed));
    }
}

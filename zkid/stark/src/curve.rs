//! Constants of the point additions: the tables of multiples of `G` and of the key of the DMV.
//!
//! `u1*G + u2*Q` is computed with windows of 2 bits. For window `i` with value `d`,
//! the table entry `(d + 1) * 4^i * P` is added, so that a point is added in every window
//! and no window needs a special case. The sum starts at an offset point `O`
//! of which nobody knows a relation to `G` and `Q`; therefore the points that are added
//! are never equal or inverse to each other for an honest prover
//! (and the circuit rejects these cases for every prover).
//! In the end, the constant `K = -(O + C_G + C_Q)` with `C_P = sum(4^i) * P` is added.

use std::sync::OnceLock;

use p256::elliptic_curve::group::Group as _;
use p256::elliptic_curve::point::DecompressPoint as _;
use p256::elliptic_curve::sec1::{FromEncodedPoint as _, ToEncodedPoint as _};
use p256::elliptic_curve::subtle::Choice;
use p256::{AffinePoint, EncodedPoint, FieldBytes, ProjectivePoint};
use sha2::{Digest as _, Sha256};
use zkid_statement::VIRGINIA_DMV_PUBLIC_KEY;

use crate::schedule::{TABLE_ENTRIES, WINDOWS};

/// A point: x- and y-coordinate as little-endian bytes.
pub type PointLimbs = [u8; 64];

pub struct Tables {
    /// Start of the sum.
    pub offset: PointLimbs,
    /// Multiples of the generator for each window.
    pub g: Vec<[PointLimbs; TABLE_ENTRIES]>,
    /// Multiples of the key of the DMV for each window.
    pub q: Vec<[PointLimbs; TABLE_ENTRIES]>,
    /// Removes the offsets.
    pub fix: PointLimbs,
}

pub fn limbs(point: &ProjectivePoint) -> PointLimbs {
    let encoded = point.to_affine().to_encoded_point(false);
    let mut out = [0u8; 64];
    let x = encoded.x().expect("identity has no coordinates");
    let y = encoded.y().expect("identity has no coordinates");
    for i in 0..32 {
        out[i] = x[31 - i];
        out[32 + i] = y[31 - i];
    }
    out
}

/// Returns a point nobody knows the discrete logarithm of: its x-coordinate is a hash.
fn offset_point() -> ProjectivePoint {
    for counter in 0u8..=255 {
        let mut hasher = Sha256::new();
        hasher.update(b"zkid: offset point of the sum on P-256");
        hasher.update([counter]);
        let x = FieldBytes::from(<[u8; 32]>::from(hasher.finalize()));
        if let Some(point) =
            Option::<AffinePoint>::from(AffinePoint::decompress(&x, Choice::from(0)))
        {
            return point.into();
        }
    }
    unreachable!("half of all x-coordinates are on the curve");
}

fn dmv_key() -> ProjectivePoint {
    let encoded = EncodedPoint::from_bytes(VIRGINIA_DMV_PUBLIC_KEY).expect("bad key");
    Option::<AffinePoint>::from(AffinePoint::from_encoded_point(&encoded))
        .expect("bad key")
        .into()
}

fn table(point: ProjectivePoint) -> (Vec<[PointLimbs; TABLE_ENTRIES]>, ProjectivePoint) {
    let mut table = Vec::with_capacity(WINDOWS);
    let mut correction = ProjectivePoint::IDENTITY;
    let mut base = point;
    for _window in 0..WINDOWS {
        let mut entries = [[0u8; 64]; TABLE_ENTRIES];
        let mut multiple = base;
        for entry in &mut entries {
            *entry = limbs(&multiple);
            multiple += base;
        }
        table.push(entries);
        correction += base;
        base = base.double().double();
    }
    (table, correction)
}

pub fn tables() -> &'static Tables {
    static TABLES: OnceLock<Tables> = OnceLock::new();
    TABLES.get_or_init(|| {
        let offset = offset_point();
        let (g, correction_g) = table(ProjectivePoint::GENERATOR);
        let (q, correction_q) = table(dmv_key());
        Tables {
            offset: limbs(&offset),
            g,
            q,
            fix: limbs(&-(offset + correction_g + correction_q)),
        }
    })
}

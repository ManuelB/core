//! Fills the trace for a signed barcode.
//!
//! This mirrors `air.rs`: every value written here is checked by a constraint there.
//! The numbers are computed with big integers; that the trace fulfils the constraints
//! is checked in the tests (and in debug builds by the prover).

use num_bigint::{BigInt, Sign};
use zkid_statement::SignedBarcode;

use crate::curve::{tables, PointLimbs};
use crate::schedule::*;

/// The prime of the base field of the proof system (BabyBear), for negative values.
const FIELD: i64 = 2013265921;

/// A 256-bit number as little-endian bytes.
type Limbs = [u8; 32];

/// The trace as numbers below the prime of the field, and the public values.
pub struct Witness {
    pub trace: Vec<u32>,
    pub public_values: Vec<u32>,
}

/// Returns the public values for the public bytes of the message and the fingerprint.
///
/// `family_name` and `given_name` are padded with spaces to 40 bytes, `expires` is `MMDDYYYY`.
pub fn public_values(
    family_name: &[u8; 40],
    given_name: &[u8; 40],
    expires: &[u8; 8],
    fingerprint: &[u8],
) -> Vec<u32> {
    use zkid_statement::layout;

    let mut message = vec![0u8; BLOCKS * 64];
    message[layout::FAMILY_NAME].copy_from_slice(family_name);
    message[layout::GIVEN_NAME].copy_from_slice(given_name);
    message[layout::EXPIRES].copy_from_slice(expires);

    let mut values = Vec::with_capacity(NUM_PUBLIC_VALUES);
    for word in public_words() {
        for half in 0..2 {
            let mut value = 0u32;
            for byte in 0..2 {
                let pos = word * 4 + 2 * half + byte;
                value <<= 8;
                if is_public(pos) {
                    value |= u32::from(message[pos]);
                }
            }
            values.push(value);
        }
    }
    assert!(fingerprint.len() <= 32);
    let mut padded = [0u8; 32];
    padded[..fingerprint.len()].copy_from_slice(fingerprint);
    values.extend(padded.iter().map(|&byte| u32::from(byte)));
    values.push(fingerprint.len() as u32);
    assert_eq!(values.len(), NUM_PUBLIC_VALUES);
    values
}

fn int(limbs: &Limbs) -> BigInt {
    BigInt::from_bytes_le(Sign::Plus, limbs)
}

fn to_limbs(value: &BigInt) -> Limbs {
    assert!(value.sign() != Sign::Minus);
    let (_, bytes) = value.to_bytes_le();
    assert!(bytes.len() <= 32);
    let mut limbs = [0u8; 32];
    limbs[..bytes.len()].copy_from_slice(&bytes);
    limbs
}

fn reversed(bytes: &[u8; 32]) -> Limbs {
    let mut limbs = *bytes;
    limbs.reverse();
    limbs
}

/// Returns `value` modulo `modulus` in `0..modulus`.
fn reduce(value: BigInt, modulus: &BigInt) -> BigInt {
    ((value % modulus) + modulus) % modulus
}

fn invert(value: &BigInt, modulus: &BigInt) -> BigInt {
    // the moduli are primes
    let inverse = value.modpow(&(modulus - 2), modulus);
    assert_eq!(reduce(value * &inverse, modulus), BigInt::from(1));
    inverse
}

/// Values of the registers in the current row.
#[derive(Clone)]
struct Registers {
    ax: Limbs,
    ay: Limbs,
    l: Limbs,
    c: Limbs,
    s: Limbs,
    r: Limbs,
    z: Limbs,
    /// The windows of the scalar that are not yet used.
    sr: [u8; WINDOWS],
}

struct Builder {
    trace: Vec<u32>,
}

impl Builder {
    fn set(&mut self, row: usize, column: usize, value: i64) {
        let value = if value < 0 { value + FIELD } else { value };
        assert!((0..FIELD).contains(&value));
        self.trace[row * WIDTH + column] = value as u32;
    }

    fn set_bits(&mut self, row: usize, column: usize, value: u64, bits: usize) {
        assert!(bits == 64 || value >> bits == 0, "value does not fit");
        for bit in 0..bits {
            self.set(row, column + bit, ((value >> bit) & 1) as i64);
        }
    }

    fn set_limbs(&mut self, row: usize, column: usize, limbs: &Limbs) {
        for (i, &limb) in limbs.iter().enumerate() {
            self.set(row, column + i, i64::from(limb));
        }
    }

    fn set_registers(&mut self, row: usize, registers: &Registers) {
        self.set_limbs(row, RAX, &registers.ax);
        self.set_limbs(row, RAY, &registers.ay);
        self.set_limbs(row, RL, &registers.l);
        self.set_limbs(row, RC, &registers.c);
        self.set_limbs(row, RS, &registers.s);
        self.set_limbs(row, RR, &registers.r);
        self.set_limbs(row, RZ, &registers.z);
        for (window, &digit) in registers.sr.iter().enumerate() {
            self.set(row, SR + window, i64::from(digit));
        }
    }

    /// Fills a multiplication row: `X * Y - L = q * m` with the new number `N`.
    fn multiplication(
        &mut self,
        row: usize,
        x: &[i64; 32],
        y: &[i64; 32],
        linear: &[i64; 32],
        modulus: &Limbs,
        new: &Limbs,
    ) {
        for limb in 0..LIMBS {
            self.set(row, X + limb, x[limb]);
            self.set(row, Y + limb, y[limb]);
            self.set_bits(row, NB + 8 * limb, u64::from(new[limb]), 8);
        }

        let value = |limbs: &[i64; 32]| -> BigInt {
            limbs
                .iter()
                .rev()
                .fold(BigInt::from(0), |sum, &limb| sum * 256 + limb)
        };
        let m = int(modulus);
        let product = value(x) * value(y) - value(linear);
        assert_eq!(
            &product % &m,
            BigInt::from(0),
            "row {row}: not divisible by the modulus"
        );
        let quotient = product / &m;

        // The quotient is shifted to be positive.
        let shifted: BigInt = quotient + (BigInt::from(1) << 257);
        assert!(shifted.sign() != Sign::Minus && shifted.bits() <= Q_BITS as u64);
        let (_, mut bytes) = shifted.to_bytes_le();
        bytes.resize(33, 0);
        let mut q = [0i64; 33];
        for limb in 0..33 {
            let bits = if limb == 32 { Q_BITS - 256 } else { 8 };
            self.set_bits(row, QB + 8 * limb, u64::from(bytes[limb]), bits);
            q[limb] = i64::from(bytes[limb]) - if limb == 32 { 2 } else { 0 };
        }

        // Carries of the coefficients.
        let mut carry = 0i64;
        for k in 0..2 * LIMBS {
            let mut sum = carry;
            for i in 0..LIMBS {
                if k >= i && k - i < LIMBS {
                    sum += x[i] * y[k - i];
                }
            }
            for (i, &limb) in q.iter().enumerate() {
                if k >= i && k - i < LIMBS {
                    sum -= limb * i64::from(modulus[k - i]);
                }
            }
            if k < LIMBS {
                sum -= linear[k];
            }
            assert_eq!(sum % 256, 0, "row {row}: coefficient {k}");
            carry = sum / 256;
            if k < CARRIES {
                let half = 1i64 << (CARRY_BITS - 1);
                assert!(
                    (-half..half).contains(&carry),
                    "row {row}: carry {k} out of range"
                );
                self.set_bits(row, CB + k * CARRY_BITS, (carry + half) as u64, CARRY_BITS);
            } else {
                assert_eq!(carry, 0, "row {row}: the numbers are not equal");
            }
        }
    }
}

fn signed(limbs: &Limbs) -> [i64; 32] {
    limbs.map(i64::from)
}

fn difference(a: &Limbs, b: &Limbs) -> [i64; 32] {
    core::array::from_fn(|i| i64::from(a[i]) - i64::from(b[i]))
}

const ZERO: [i64; 32] = [0; 32];
const ONE: [i64; 32] = {
    let mut one = [0; 32];
    one[0] = 1;
    one
};

/// Fills the rows of SHA-256 and returns the digest as a number.
fn sha256(builder: &mut Builder, message: &[u8]) -> Limbs {
    let mut padded = message.to_vec();
    padded.push(0x80);
    padded.resize(BLOCKS * 64 - 8, 0);
    padded.extend(((message.len() as u64) * 8).to_be_bytes());
    assert_eq!(padded.len(), BLOCKS * 64);

    let halves = |value: u32| (u64::from(value & 0xffff), u64::from(value >> 16));
    let mut hash = SHA_IV;
    for block in 0..BLOCKS {
        let mut state = hash;
        let mut window = [0u32; 16];
        for i in 0..64 {
            let row = block * BLOCK_ROWS + i;
            // the word of this round
            let w = if i < 16 {
                let pos = block * 64 + i * 4;
                u32::from_be_bytes([
                    padded[pos],
                    padded[pos + 1],
                    padded[pos + 2],
                    padded[pos + 3],
                ])
            } else {
                // filled in by the previous round
                window[15]
            };
            window[15] = w;
            for (v, &value) in state.iter().enumerate() {
                builder.set_bits(row, ST + v * 32, u64::from(value), 32);
            }
            for (j, &value) in window.iter().enumerate() {
                builder.set_bits(row, WW + j * 32, u64::from(value), 32);
            }
            for (v, &value) in hash.iter().enumerate() {
                builder.set(row, HREG + 2 * v, i64::from(value & 0xffff));
                builder.set(row, HREG + 2 * v + 1, i64::from(value >> 16));
            }

            let [a, b, c, d, e, f, g, h] = state;
            let big_sigma1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let big_sigma0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let ch = (e & f) ^ (!e & g);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t1 = [h, big_sigma1, ch, SHA_K[i], w];
            let t2 = [big_sigma0, maj];
            let sum = |terms: &[u32], carry_in: u64, half: usize| -> u64 {
                terms
                    .iter()
                    .map(|&term| {
                        if half == 0 {
                            halves(term).0
                        } else {
                            halves(term).1
                        }
                    })
                    .sum::<u64>()
                    + carry_in
            };
            let a_terms: Vec<u32> = t1.iter().chain(&t2).copied().collect();
            let a_lo = sum(&a_terms, 0, 0);
            let a_hi = sum(&a_terms, a_lo >> 16, 1);
            builder.set_bits(row, SC, a_lo >> 16, 3);
            builder.set_bits(row, SC + 3, a_hi >> 16, 3);
            let e_terms: Vec<u32> = t1.iter().chain(&[d]).copied().collect();
            let e_lo = sum(&e_terms, 0, 0);
            let e_hi = sum(&e_terms, e_lo >> 16, 1);
            builder.set_bits(row, SC + 6, e_lo >> 16, 3);
            builder.set_bits(row, SC + 9, e_hi >> 16, 3);
            let new_a = ((a_hi & 0xffff) << 16 | (a_lo & 0xffff)) as u32;
            let new_e = ((e_hi & 0xffff) << 16 | (e_lo & 0xffff)) as u32;
            state = [new_a, a, b, c, new_e, e, f, g];

            // the schedule of the next round
            if i <= 62 {
                let mut next = [0u32; 16];
                next[..15].copy_from_slice(&window[1..]);
                if i + 1 >= 16 {
                    let x = window[14];
                    let sigma1 = x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10);
                    let x = window[1];
                    let sigma0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
                    let terms = [sigma1, window[9], sigma0, window[0]];
                    let w_lo = sum(&terms, 0, 0);
                    let w_hi = sum(&terms, w_lo >> 16, 1);
                    builder.set_bits(row, SC + 12, w_lo >> 16, 2);
                    builder.set_bits(row, SC + 14, w_hi >> 16, 2);
                    next[15] = ((w_hi & 0xffff) << 16 | (w_lo & 0xffff)) as u32;
                }
                window = next;
            }
        }

        // the row after the last round
        let row = block * BLOCK_ROWS + 64;
        for (v, &value) in state.iter().enumerate() {
            builder.set_bits(row, ST + v * 32, u64::from(value), 32);
        }
        let mut next_hash = [0u32; 8];
        for v in 0..8 {
            builder.set(row, HREG + 2 * v, i64::from(hash[v] & 0xffff));
            builder.set(row, HREG + 2 * v + 1, i64::from(hash[v] >> 16));
            let lo = halves(hash[v]).0 + halves(state[v]).0;
            let hi = halves(hash[v]).1 + halves(state[v]).1 + (lo >> 16);
            builder.set_bits(row, SC + 2 * v, lo >> 16, 1);
            builder.set_bits(row, SC + 2 * v + 1, hi >> 16, 1);
            next_hash[v] = ((hi & 0xffff) << 16 | (lo & 0xffff)) as u32;
            assert_eq!(next_hash[v], hash[v].wrapping_add(state[v]));
        }
        hash = next_hash;
    }

    for (v, &value) in hash.iter().enumerate() {
        builder.set_bits(ROW_DIGEST, ST + v * 32, u64::from(value), 32);
    }
    let mut digest = [0u8; 32];
    for (v, value) in hash.iter().enumerate() {
        digest[4 * v..4 * v + 4].copy_from_slice(&value.to_be_bytes());
    }
    reversed(&digest)
}

/// Fills the four rows that add a point of the table to the point in the registers.
fn add_point(builder: &mut Builder, start: usize, registers: &mut Registers, point: &PointLimbs) {
    let p = int(&P_LIMBS);
    let tx: Limbs = point[..32].try_into().unwrap();
    let ty: Limbs = point[32..].try_into().unwrap();
    let (ax, ay) = (registers.ax, registers.ay);

    let dx = reduce(int(&tx) - int(&ax), &p);
    assert!(
        dx != BigInt::from(0),
        "the points have the same x-coordinate"
    );
    let inverse = invert(&dx, &p);
    let lambda = reduce((int(&ty) - int(&ay)) * &inverse, &p);
    let cx = reduce(&lambda * &lambda - int(&ax) - int(&tx), &p);
    let cy = reduce(&lambda * (int(&ax) - &cx) - int(&ay), &p);
    let (inverse, lambda, cx, cy) = (
        to_limbs(&inverse),
        to_limbs(&lambda),
        to_limbs(&cx),
        to_limbs(&cy),
    );

    let digit = usize::from(registers.sr[0]);
    for step in 0..ADD_ROWS {
        builder.set(start + step, OH + digit, 1);
    }

    // inverse * (tx - ax) = 1
    builder.set_registers(start, registers);
    builder.multiplication(
        start,
        &signed(&inverse),
        &difference(&tx, &ax),
        &ONE,
        &P_LIMBS,
        &inverse,
    );
    // lambda * (tx - ax) = ty - ay
    builder.set_registers(start + 1, registers);
    builder.multiplication(
        start + 1,
        &signed(&lambda),
        &difference(&tx, &ax),
        &difference(&ty, &ay),
        &P_LIMBS,
        &lambda,
    );
    // lambda^2 = cx + ax + tx
    registers.l = lambda;
    builder.set_registers(start + 2, registers);
    let sum: [i64; 32] =
        core::array::from_fn(|i| i64::from(cx[i]) + i64::from(ax[i]) + i64::from(tx[i]));
    builder.multiplication(
        start + 2,
        &signed(&lambda),
        &signed(&lambda),
        &sum,
        &P_LIMBS,
        &cx,
    );
    // lambda * (ax - cx) = cy + ay
    registers.c = cx;
    builder.set_registers(start + 3, registers);
    let sum: [i64; 32] = core::array::from_fn(|i| i64::from(cy[i]) + i64::from(ay[i]));
    builder.multiplication(
        start + 3,
        &signed(&lambda),
        &difference(&ax, &cx),
        &sum,
        &P_LIMBS,
        &cy,
    );

    registers.ax = cx;
    registers.ay = cy;
    registers.l = [0; 32];
    registers.c = [0; 32];
    registers.sr.rotate_left(1);
    registers.sr[WINDOWS - 1] = 0;
}

fn windows(scalar: &Limbs) -> [u8; WINDOWS] {
    core::array::from_fn(|window| (scalar[window / 4] >> (2 * (window % 4))) & 3)
}

/// Fills the trace for the barcode and the fingerprint the proof is bound to.
pub fn witness(barcode: &SignedBarcode, fingerprint: &[u8]) -> Witness {
    use zkid_statement::layout;

    let mut builder = Builder {
        trace: vec![0u32; ROWS * WIDTH],
    };
    let tables = tables();
    let n = int(&N_LIMBS);

    let z = sha256(&mut builder, &barcode.message);
    let s = reversed(&barcode.s);
    let r = reversed(&barcode.r);

    let mut registers = Registers {
        ax: [0; 32],
        ay: [0; 32],
        l: [0; 32],
        c: [0; 32],
        s: [0; 32],
        r: [0; 32],
        z,
        sr: [0; WINDOWS],
    };

    // s is introduced
    builder.set_registers(ROW_SI, &registers);
    builder.multiplication(ROW_SI, &ZERO, &ZERO, &ZERO, &N_LIMBS, &s);
    registers.s = s;
    // s * sinv = 1
    let s_inverse = to_limbs(&invert(&int(&s), &n));
    builder.set_registers(ROW_SINV, &registers);
    builder.multiplication(
        ROW_SINV,
        &signed(&s),
        &signed(&s_inverse),
        &ONE,
        &N_LIMBS,
        &s_inverse,
    );
    // s * u1 = z
    let u1 = to_limbs(&reduce(int(&z) * int(&s_inverse), &n));
    builder.set_registers(ROW_U1, &registers);
    builder.multiplication(
        ROW_U1,
        &signed(&s),
        &signed(&u1),
        &signed(&z),
        &N_LIMBS,
        &u1,
    );
    registers.z = [0; 32];
    registers.sr = windows(&u1);
    registers.ax = tables.offset[..32].try_into().unwrap();
    registers.ay = tables.offset[32..].try_into().unwrap();

    for window in 0..WINDOWS {
        let point = tables.g[window][usize::from(registers.sr[0])];
        add_point(
            &mut builder,
            ROW_G + window * ADD_ROWS,
            &mut registers,
            &point,
        );
    }

    // r is introduced
    builder.set_registers(ROW_RI, &registers);
    builder.multiplication(ROW_RI, &ZERO, &ZERO, &ZERO, &N_LIMBS, &r);
    registers.r = r;
    // r * rinv = 1
    let r_inverse = to_limbs(&invert(&int(&r), &n));
    builder.set_registers(ROW_RINV, &registers);
    builder.multiplication(
        ROW_RINV,
        &signed(&r),
        &signed(&r_inverse),
        &ONE,
        &N_LIMBS,
        &r_inverse,
    );
    // s * u2 = r
    let u2 = to_limbs(&reduce(int(&r) * int(&s_inverse), &n));
    builder.set_registers(ROW_U2, &registers);
    builder.multiplication(
        ROW_U2,
        &signed(&s),
        &signed(&u2),
        &signed(&r),
        &N_LIMBS,
        &u2,
    );
    registers.s = [0; 32];
    registers.sr = windows(&u2);

    for window in 0..WINDOWS {
        let point = tables.q[window][usize::from(registers.sr[0])];
        add_point(
            &mut builder,
            ROW_Q + window * ADD_ROWS,
            &mut registers,
            &point,
        );
    }
    add_point(&mut builder, ROW_FIX, &mut registers, &tables.fix);

    // x + N = p - 1: the x-coordinate is less than p
    let x = registers.ax;
    let rest = to_limbs(&(int(&P_LIMBS) - 1 - int(&x)));
    let mut p_minus_1 = signed(&P_LIMBS);
    p_minus_1[0] -= 1;
    let linear: [i64; 32] =
        core::array::from_fn(|i| i64::from(x[i]) + i64::from(rest[i]) - p_minus_1[i]);
    builder.set_registers(ROW_XC, &registers);
    builder.multiplication(ROW_XC, &ZERO, &ZERO, &linear, &P_LIMBS, &rest);

    // x = r + c * n
    let c = i64::from(int(&x) >= n);
    let linear: [i64; 32] =
        core::array::from_fn(|i| i64::from(x[i]) - i64::from(r[i]) - c * i64::from(N_LIMBS[i]));
    let mut bit = [0u8; 32];
    bit[0] = c as u8;
    builder.set_registers(ROW_RC, &registers);
    builder.multiplication(ROW_RC, &ZERO, &ZERO, &linear, &P_LIMBS, &bit);

    let field = |range: core::ops::Range<usize>| -> &[u8] { &barcode.message[range] };
    let public_values = public_values(
        field(layout::FAMILY_NAME).try_into().unwrap(),
        field(layout::GIVEN_NAME).try_into().unwrap(),
        field(layout::EXPIRES).try_into().unwrap(),
        fingerprint,
    );
    Witness {
        trace: builder.trace,
        public_values,
    }
}

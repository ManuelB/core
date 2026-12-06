//! The constraints.
//!
//! Rows `0..ROW_DIGEST` compute SHA-256 of the message, one round per row.
//! The bytes of the message that the layout fixes are compared with the preprocessed trace,
//! the public bytes (name, expiration date) with the public values.
//! The following rows verify the ECDSA signature for the digest with the key of the DMV.
//! They all use one constraint for big numbers:
//!
//! ```text
//! X * Y - L = q * m
//! ```
//!
//! with factors `X` and `Y`, a linear part `L`, a quotient `q` and the modulus `m`
//! (the prime `p` of the curve or the order `n` of the group), all as limbs of 8 bits.
//! What `X`, `Y` and `L` are depends on the kind of the row; every row introduces
//! at most one new number `N`, whose bits are columns, so that its limbs are known to be bytes.
//! See `schedule.rs` for the rows and the columns.

use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::{Field, PrimeCharacteristicRing};
use p3_matrix::dense::RowMajorMatrix;

use crate::curve::tables;
use crate::schedule::*;

/// The circuit. It has no parameters: the preprocessed trace is part of it.
#[derive(Debug, Clone, Copy, Default)]
pub struct LicenseAir;

impl<F: Field> BaseAir<F> for LicenseAir {
    fn width(&self) -> usize {
        WIDTH
    }

    fn preprocessed_width(&self) -> usize {
        PRE_WIDTH
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<F>> {
        let values = preprocessed_rows()
            .into_iter()
            .flatten()
            .map(F::from_u32)
            .collect();
        Some(RowMajorMatrix::new(values, PRE_WIDTH))
    }

    fn num_public_values(&self) -> usize {
        NUM_PUBLIC_VALUES
    }
}

/// Returns the preprocessed trace.
pub fn preprocessed_rows() -> Vec<Vec<u32>> {
    let mut rows = vec![vec![0u32; PRE_WIDTH]; ROWS];

    // SHA-256
    let template = padded_template();
    let public_words = public_words();
    for block in 0..BLOCKS {
        for i in 0..BLOCK_ROWS {
            let row = &mut rows[block * BLOCK_ROWS + i];
            if i == 0 {
                row[S_START] = 1;
            }
            if i == 64 {
                row[S_FINAL] = 1;
                continue;
            }
            row[S_ROUND] = 1;
            row[K_LO] = SHA_K[i] & 0xffff;
            row[K_HI] = SHA_K[i] >> 16;
            if i <= 62 {
                row[S_SHIFT] = 1;
                if i + 1 >= 16 {
                    row[S_SCHED] = 1;
                }
            }
            if i < 16 {
                let word = block * 16 + i;
                for byte in 0..4 {
                    let pos = word * 4 + byte;
                    if let Some(value) = template[pos] {
                        row[MC + byte] = 1;
                        row[CV + byte] = u32::from(value);
                    }
                    if is_public(pos) {
                        row[MP + byte] = 1;
                    }
                }
                if let Some(index) = public_words.iter().position(|&w| w == word) {
                    row[PS + index] = 1;
                }
            }
        }
    }
    rows[0][S_INIT] = 1;
    rows[ROW_DIGEST][S_DIGEST] = 1;

    // signature
    let tables = tables();
    for (row, kind, mod_n) in [
        (ROW_SI, T_SI, true),
        (ROW_SINV, T_SINV, true),
        (ROW_U1, T_U1, true),
        (ROW_RI, T_RI, true),
        (ROW_RINV, T_RINV, true),
        (ROW_U2, T_U2, true),
        (ROW_XC, T_XC, false),
        (ROW_RC, T_RC, false),
    ] {
        rows[row][S_MM] = 1;
        rows[row][kind] = 1;
        rows[row][S_MODN] = u32::from(mod_n);
    }
    let mut additions: Vec<(usize, [[u8; 64]; TABLE_ENTRIES])> = Vec::new();
    for window in 0..WINDOWS {
        additions.push((ROW_G + window * ADD_ROWS, tables.g[window]));
        additions.push((ROW_Q + window * ADD_ROWS, tables.q[window]));
    }
    additions.push((ROW_FIX, [tables.fix; TABLE_ENTRIES]));
    for (start, entries) in additions {
        for (step, kind) in [T_E0, T_E1, T_E2, T_E3].into_iter().enumerate() {
            let row = &mut rows[start + step];
            row[S_MM] = 1;
            row[kind] = 1;
            for (entry, point) in entries.iter().enumerate() {
                for (limb, &value) in point.iter().enumerate() {
                    row[TAB + entry * 2 * LIMBS + limb] = u32::from(value);
                }
            }
        }
    }

    // registers
    for row in ROW_SINV..ROW_U2 {
        rows[row][KEEP_RS] = 1;
    }
    for row in ROW_SI..ROW_U1 {
        rows[row][KEEP_RZ] = 1;
    }
    for row in ROW_RINV..ROW_RC {
        rows[row][KEEP_RR] = 1;
    }
    for row in ROW_G..ROW_RC {
        // the last row of an addition replaces the point
        if rows[row][T_E3] == 0 {
            rows[row][KEEP_RA] = 1;
        }
        if rows[row][T_E0] + rows[row][T_E1] + rows[row][T_E2] == 1 {
            rows[row][KEEP_SR] = 1;
        }
    }
    rows
}

impl<AB: AirBuilder> Air<AB> for LicenseAir
where
    AB::F: Field,
{
    #[allow(clippy::too_many_lines)]
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let l: Vec<AB::Var> = main.current_slice().to_vec();
        let n: Vec<AB::Var> = main.next_slice().to_vec();
        let pre: Vec<AB::Var> = builder.preprocessed().current_slice().to_vec();
        let pv: Vec<AB::Expr> = builder
            .public_values()
            .iter()
            .map(|&value| value.into())
            .collect();

        let num = |value: u32| AB::Expr::from_u32(value);
        let p = |column: usize| -> AB::Expr { pre[column].into() };
        // Sum of `bits[i] * 2^i`.
        let pack = |bits: &[AB::Expr]| -> AB::Expr {
            bits.iter()
                .enumerate()
                .fold(AB::Expr::ZERO, |sum, (i, bit)| {
                    sum + bit.clone() * num(1 << i)
                })
        };
        let xor3 = |a: &AB::Expr, b: &AB::Expr, c: &AB::Expr| -> AB::Expr {
            let ab = a.clone() * b.clone();
            a.clone() + b.clone() + c.clone()
                - (ab.clone() + a.clone() * c.clone() + b.clone() * c.clone()) * num(2)
                + ab * c.clone() * num(4)
        };
        let xor2 = |a: &AB::Expr, b: &AB::Expr| -> AB::Expr {
            a.clone() + b.clone() - a.clone() * b.clone() * num(2)
        };

        // All bit columns hold bits.
        for column in POOL..POOL + POOL_BITS {
            builder.assert_bool(l[column]);
        }
        for column in OH..OH + TABLE_ENTRIES {
            builder.assert_bool(l[column]);
        }

        // ------------------------------------------------------------------
        // SHA-256
        // ------------------------------------------------------------------
        let word = |row: &[AB::Var], start: usize| -> Vec<AB::Expr> {
            (0..32).map(|bit| row[start + bit].into()).collect()
        };
        let lo = |bits: &[AB::Expr]| pack(&bits[..16]);
        let hi = |bits: &[AB::Expr]| pack(&bits[16..]);
        let state: Vec<Vec<AB::Expr>> = (0..8).map(|v| word(&l, ST + v * 32)).collect();
        let next_state: Vec<Vec<AB::Expr>> = (0..8).map(|v| word(&n, ST + v * 32)).collect();
        let window: Vec<Vec<AB::Expr>> = (0..16).map(|w| word(&l, WW + w * 32)).collect();
        let next_window: Vec<Vec<AB::Expr>> = (0..16).map(|w| word(&n, WW + w * 32)).collect();
        let carry = |start: usize, bits: usize| -> AB::Expr {
            let bits: Vec<AB::Expr> = (0..bits).map(|bit| l[SC + start + bit].into()).collect();
            pack(&bits)
        };

        let (a, b, c, d) = (&state[0], &state[1], &state[2], &state[3]);
        let (e, f, g, h) = (&state[4], &state[5], &state[6], &state[7]);
        // rotr(x, r) has bit (j + r) % 32 of x at position j
        let big_sigma1: Vec<AB::Expr> = (0..32)
            .map(|j| xor3(&e[(j + 6) % 32], &e[(j + 11) % 32], &e[(j + 25) % 32]))
            .collect();
        let big_sigma0: Vec<AB::Expr> = (0..32)
            .map(|j| xor3(&a[(j + 2) % 32], &a[(j + 13) % 32], &a[(j + 22) % 32]))
            .collect();
        let ch: Vec<AB::Expr> = (0..32)
            .map(|j| e[j].clone() * f[j].clone() + g[j].clone() - e[j].clone() * g[j].clone())
            .collect();
        let maj: Vec<AB::Expr> = (0..32)
            .map(|j| {
                let ab = a[j].clone() * b[j].clone();
                ab.clone() + a[j].clone() * c[j].clone() + b[j].clone() * c[j].clone()
                    - ab * c[j].clone() * num(2)
            })
            .collect();
        let w = &window[15];

        // Round: a' = T1 + T2, e' = d + T1, the other variables move on.
        let round = p(S_ROUND);
        let t1_lo = lo(h) + lo(&big_sigma1) + lo(&ch) + p(K_LO) + lo(w);
        let t1_hi = hi(h) + hi(&big_sigma1) + hi(&ch) + p(K_HI) + hi(w);
        let (ca_lo, ca_hi) = (carry(0, 3), carry(3, 3));
        let (ce_lo, ce_hi) = (carry(6, 3), carry(9, 3));
        builder.assert_zero(
            round.clone()
                * (lo(&next_state[0]) + ca_lo.clone() * num(1 << 16)
                    - t1_lo.clone()
                    - lo(&big_sigma0)
                    - lo(&maj)),
        );
        builder.assert_zero(
            round.clone()
                * (hi(&next_state[0]) + ca_hi * num(1 << 16)
                    - t1_hi.clone()
                    - hi(&big_sigma0)
                    - hi(&maj)
                    - ca_lo),
        );
        builder.assert_zero(
            round.clone() * (lo(&next_state[4]) + ce_lo.clone() * num(1 << 16) - lo(d) - t1_lo),
        );
        builder.assert_zero(
            round.clone() * (hi(&next_state[4]) + ce_hi * num(1 << 16) - hi(d) - t1_hi - ce_lo),
        );
        for (to, from) in [(1, 0), (2, 1), (3, 2), (5, 4), (6, 5), (7, 6)] {
            for bit in 0..32 {
                builder.assert_zero(
                    round.clone() * (next_state[to][bit].clone() - state[from][bit].clone()),
                );
            }
        }
        for i in 0..16 {
            builder.assert_zero(round.clone() * (n[HREG + i] - l[HREG + i]));
        }

        // Message schedule.
        let shift = p(S_SHIFT);
        for w in 0..15 {
            for bit in 0..32 {
                builder.assert_zero(
                    shift.clone() * (next_window[w][bit].clone() - window[w + 1][bit].clone()),
                );
            }
        }
        let small_sigma = |x: &[AB::Expr], r1: usize, r2: usize, s: usize| -> Vec<AB::Expr> {
            (0..32)
                .map(|j| {
                    if j + s < 32 {
                        xor3(&x[(j + r1) % 32], &x[(j + r2) % 32], &x[j + s])
                    } else {
                        xor2(&x[(j + r1) % 32], &x[(j + r2) % 32])
                    }
                })
                .collect()
        };
        // w[t+1] = sigma1(w[t-1]) + w[t-6] + sigma0(w[t-14]) + w[t-15]
        let sigma1 = small_sigma(&window[14], 17, 19, 10);
        let sigma0 = small_sigma(&window[1], 7, 18, 3);
        let sched = p(S_SCHED);
        let (cw_lo, cw_hi) = (carry(12, 2), carry(14, 2));
        builder.assert_zero(
            sched.clone()
                * (lo(&next_window[15]) + cw_lo.clone() * num(1 << 16)
                    - lo(&sigma1)
                    - lo(&window[9])
                    - lo(&sigma0)
                    - lo(&window[0])),
        );
        builder.assert_zero(
            sched
                * (hi(&next_window[15]) + cw_hi * num(1 << 16)
                    - hi(&sigma1)
                    - hi(&window[9])
                    - hi(&sigma0)
                    - hi(&window[0])
                    - cw_lo),
        );

        // Bytes of the message word: the first byte of the message is the most significant.
        let bytes: Vec<AB::Expr> = (0..4)
            .map(|byte| pack(&w[(3 - byte) * 8..(4 - byte) * 8]))
            .collect();
        for byte in 0..4 {
            builder.assert_zero(p(MC + byte) * (bytes[byte].clone() - p(CV + byte)));
        }
        for half in 0..2 {
            let masked = p(MP + 2 * half) * bytes[2 * half].clone() * num(256)
                + p(MP + 2 * half + 1) * bytes[2 * half + 1].clone();
            let expected = (0..PUBLIC_WORDS).fold(AB::Expr::ZERO, |sum, index| {
                sum + p(PS + index) * pv[2 * index + half].clone()
            });
            builder.assert_zero(masked - expected);
        }

        // After the last round: add the hash value of the previous block.
        let fin = p(S_FINAL);
        for v in 0..8 {
            let carry_lo: AB::Expr = l[SC + 2 * v].into();
            let carry_hi: AB::Expr = l[SC + 2 * v + 1].into();
            builder.assert_zero(
                fin.clone()
                    * (lo(&next_state[v]) + carry_lo.clone() * num(1 << 16)
                        - l[HREG + 2 * v]
                        - lo(&state[v])),
            );
            builder.assert_zero(
                fin.clone()
                    * (hi(&next_state[v]) + carry_hi * num(1 << 16)
                        - l[HREG + 2 * v + 1]
                        - hi(&state[v])
                        - carry_lo),
            );
        }
        // First row of a block: remember the hash value.
        let start = p(S_START);
        let init = p(S_INIT);
        for v in 0..8 {
            builder.assert_zero(start.clone() * (lo(&state[v]) - l[HREG + 2 * v]));
            builder.assert_zero(start.clone() * (hi(&state[v]) - l[HREG + 2 * v + 1]));
            for bit in 0..32 {
                builder.assert_zero(
                    init.clone() * (state[v][bit].clone() - num((SHA_IV[v] >> bit) & 1)),
                );
            }
        }
        // The digest as a number: the first word is the most significant.
        let digest = p(S_DIGEST);
        for limb in 0..LIMBS {
            let bits = &state[7 - limb / 4][8 * (limb % 4)..8 * (limb % 4) + 8];
            builder.assert_zero(digest.clone() * (n[RZ + limb] - pack(bits)));
        }

        // ------------------------------------------------------------------
        // Signature
        // ------------------------------------------------------------------
        let tables = tables();
        let reg =
            |row: &[AB::Var], start: usize, limb: usize| -> AB::Expr { row[start + limb].into() };
        let new: Vec<AB::Expr> = (0..LIMBS)
            .map(|limb| {
                let bits: Vec<AB::Expr> = (0..8).map(|bit| l[NB + 8 * limb + bit].into()).collect();
                pack(&bits)
            })
            .collect();
        // The point of the table that is added.
        let table = |limb: usize| -> AB::Expr {
            (0..TABLE_ENTRIES).fold(AB::Expr::ZERO, |sum, entry| {
                sum + l[OH + entry] * p(TAB + entry * 2 * LIMBS + limb)
            })
        };
        let table_x: Vec<AB::Expr> = (0..LIMBS).map(table).collect();
        let table_y: Vec<AB::Expr> = (0..LIMBS).map(|limb| table(LIMBS + limb)).collect();
        let one = |limb: usize| num(u32::from(limb == 0));

        let (t_si, t_sinv, t_u1) = (p(T_SI), p(T_SINV), p(T_U1));
        let (t_ri, t_rinv, t_u2) = (p(T_RI), p(T_RINV), p(T_U2));
        let (t_e0, t_e1, t_e2, t_e3) = (p(T_E0), p(T_E1), p(T_E2), p(T_E3));
        let (t_xc, t_rc) = (p(T_XC), p(T_RC));

        for limb in 0..LIMBS {
            let (rax, ray) = (reg(&l, RAX, limb), reg(&l, RAY, limb));
            let (rl, rc) = (reg(&l, RL, limb), reg(&l, RC, limb));
            let (rs, rr, rz) = (reg(&l, RS, limb), reg(&l, RR, limb), reg(&l, RZ, limb));
            let nw = new[limb].clone();
            let dx = table_x[limb].clone() - rax.clone();

            // The factors.
            let x = (t_sinv.clone() + t_u1.clone() + t_u2.clone()) * rs.clone()
                + t_rinv.clone() * rr.clone()
                + (t_e0.clone() + t_e1.clone()) * nw.clone()
                + (t_e2.clone() + t_e3.clone()) * rl.clone();
            let y = (t_sinv.clone() + t_u1.clone() + t_rinv.clone() + t_u2.clone()) * nw.clone()
                + (t_e0.clone() + t_e1.clone()) * dx
                + t_e2.clone() * rl.clone()
                + t_e3.clone() * (rax.clone() - rc.clone());
            builder.assert_zero(l[X + limb] - x);
            builder.assert_zero(l[Y + limb] - y);

            // Registers.
            builder.assert_zero(t_si.clone() * (n[RS + limb] - nw.clone()));
            builder.assert_zero(p(KEEP_RS) * (n[RS + limb] - rs));
            builder.assert_zero(t_ri.clone() * (n[RR + limb] - nw.clone()));
            builder.assert_zero(p(KEEP_RR) * (n[RR + limb] - rr));
            builder.assert_zero(p(KEEP_RZ) * (n[RZ + limb] - rz));
            builder
                .assert_zero(t_u1.clone() * (n[RAX + limb] - num(u32::from(tables.offset[limb]))));
            builder.assert_zero(
                t_u1.clone() * (n[RAY + limb] - num(u32::from(tables.offset[LIMBS + limb]))),
            );
            builder.assert_zero(p(KEEP_RA) * (n[RAX + limb] - rax));
            builder.assert_zero(p(KEEP_RA) * (n[RAY + limb] - ray));
            builder.assert_zero(t_e3.clone() * (n[RAX + limb] - rc));
            builder.assert_zero(t_e3.clone() * (n[RAY + limb] - nw.clone()));
            builder.assert_zero(t_e1.clone() * (n[RL + limb] - nw.clone()));
            builder.assert_zero(t_e2.clone() * (n[RL + limb] - rl));
            builder.assert_zero(t_e2.clone() * (n[RC + limb] - nw));
        }

        // The linear part.
        let linear = |limb: usize| -> AB::Expr {
            let (rax, ray) = (reg(&l, RAX, limb), reg(&l, RAY, limb));
            let nw = new[limb].clone();
            (t_sinv.clone() + t_rinv.clone() + t_e0.clone()) * one(limb)
                + t_u1.clone() * reg(&l, RZ, limb)
                + t_u2.clone() * reg(&l, RR, limb)
                + t_e1.clone() * (table_y[limb].clone() - ray.clone())
                + t_e2.clone() * (nw.clone() + rax.clone() + table_x[limb].clone())
                + t_e3.clone() * (nw.clone() + ray)
                // x + N = p - 1
                + t_xc.clone() * (rax.clone() + nw - num(u32::from(P_LIMBS[limb] - u8::from(limb == 0))))
                // x = r + c * n with the bit c
                + t_rc.clone() * (rax - reg(&l, RR, limb) - l[NB] * num(u32::from(N_LIMBS[limb])))
        };

        // The quotient: 33 limbs minus the shift 2^257.
        let quotient: Vec<AB::Expr> = (0..=LIMBS)
            .map(|limb| {
                let bits: Vec<AB::Expr> = (8 * limb..(8 * limb + 8).min(Q_BITS))
                    .map(|bit| l[QB + bit].into())
                    .collect();
                pack(&bits) - num(if limb == LIMBS { 2 } else { 0 })
            })
            .collect();
        let modulus: Vec<AB::Expr> = (0..LIMBS)
            .map(|limb| {
                let (n_limb, p_limb) = (u32::from(N_LIMBS[limb]), u32::from(P_LIMBS[limb]));
                p(S_MODN) * (num(n_limb) - num(p_limb)) + num(p_limb)
            })
            .collect();
        let carries: Vec<AB::Expr> = (0..CARRIES)
            .map(|k| {
                let bits: Vec<AB::Expr> = (0..CARRY_BITS)
                    .map(|bit| l[CB + k * CARRY_BITS + bit].into())
                    .collect();
                pack(&bits) - num(1 << (CARRY_BITS - 1))
            })
            .collect();
        // Coefficient k of X * Y - q * m - L, with the carries: zero as a number.
        let mm = p(S_MM);
        for k in 0..2 * LIMBS {
            let mut sum = AB::Expr::ZERO;
            for i in 0..LIMBS {
                if k >= i && k - i < LIMBS {
                    sum += l[X + i] * l[Y + k - i];
                }
            }
            for i in 0..=LIMBS {
                if k >= i && k - i < LIMBS {
                    sum -= quotient[i].clone() * modulus[k - i].clone();
                }
            }
            if k > 0 {
                sum += carries[k - 1].clone();
            }
            if k < CARRIES {
                sum -= carries[k].clone() * num(256);
            }
            let linear = if k < LIMBS { linear(k) } else { AB::Expr::ZERO };
            builder.assert_zero(mm.clone() * sum - linear);
        }
        // Rows that compare numbers: the quotient is zero.
        let exact = t_xc + t_rc;
        for bit in 0..Q_BITS {
            builder.assert_zero(exact.clone() * (l[QB + bit] - num(u32::from(bit == 257))));
        }

        // The windows of the scalar and the selection of the table entry.
        let load = t_u1 + t_u2;
        for window in 0..WINDOWS {
            let digit = l[NB + 2 * window] + l[NB + 2 * window + 1] * num(2);
            builder.assert_zero(load.clone() * (n[SR + window] - digit));
            builder.assert_zero(p(KEEP_SR) * (n[SR + window] - l[SR + window]));
            if window + 1 < WINDOWS {
                builder.assert_zero(t_e3.clone() * (n[SR + window] - l[SR + window + 1]));
            } else {
                builder.assert_zero(t_e3.clone() * n[SR + window]);
            }
        }
        let adding = t_e0 + t_e1 + t_e2 + t_e3;
        let selected = (0..TABLE_ENTRIES).fold(AB::Expr::ZERO, |sum, entry| sum + l[OH + entry]);
        let digit = (0..TABLE_ENTRIES).fold(AB::Expr::ZERO, |sum, entry| {
            sum + l[OH + entry] * num(entry as u32)
        });
        builder.assert_zero(adding.clone() * (selected - AB::Expr::ONE));
        builder.assert_zero(adding * (digit - l[SR]));
    }
}

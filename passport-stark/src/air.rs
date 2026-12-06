//! Algebraic intermediate representation (AIR) of two linked SHA-2 computations.
//!
//! The trace consists of two hashing machines side by side, "outer" and "inner",
//! and of columns holding the digest of the inner message, the "link".
//! Each machine computes one round of the SHA-2 compression function per row
//! and hashes block after block; after the blocks of its message it goes on
//! hashing arbitrary blocks that nothing depends on.
//!
//! # Columns of a machine
//!
//! - `win`: the 16 words of the message schedule the round starts with, as bytes.
//!   In the first round of a block, these are the 16 words of the message block.
//! - `wb`: the bits of the words 0, 1 and 14 of `win`.
//!   Every word used by a round passes position 0 and is thereby proven to consist of bytes.
//! - `st`: the bits of the working variables `a` to `h`.
//! - `hs`: the hash value before the block as 16-bit limbs.
//! - `ca`, `ce`, `cw`, `cx`: the carries of the additions as bits.
//!
//! # Public columns
//!
//! What depends on the row number only is not part of the trace,
//! but computed by prover and verifier ("periodic columns" with the period of the whole trace):
//! the round constants, a flag marking the last round of each block
//! and selectors for the rows where bytes of a message or a digest are constrained.
//!
//! # What is constrained
//!
//! - Each row follows from the previous one by a round of SHA-2;
//!   after the last round of a block, the hash value before the block is added
//!   and the next row starts with the result and with a new, unconstrained message block.
//! - The first row starts with the initial hash value.
//! - In the first row of a block of the message, the bytes of the padding
//!   and the bytes fixed by the statement have their values
//!   and, in the outer message, the bytes at the link offset equal the link columns.
//! - In the row after the last block of the message, the state is the digest:
//!   it equals the digest of the statement (outer) resp. the link columns (inner).

use std::borrow::Cow;
use std::collections::BTreeMap;

use anyhow::{Result, ensure};
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_field::PrimeCharacteristicRing;
use p3_matrix::dense::RowMajorMatrix;

use crate::sha2::{COPIED, HashAlg, Round, digest_bytes, rounds};
use crate::{Statement, Val};

/// Maximum length of the outer message in bytes.
pub(crate) const MAX_OUTER_LEN: usize = 4096;

/// Maximum length of the inner message in bytes.
pub(crate) const MAX_INNER_LEN: usize = 1024;

/// Minimum height of the trace.
///
/// The hiding commitment scheme needs some rows to hide the opened values in.
const MIN_HEIGHT: usize = 256;

/// What a byte is constrained to be equal to.
#[derive(Debug, Clone, Copy)]
enum Target {
    /// A constant of the statement.
    Const(u8),

    /// The link column with the given index.
    Link(usize),
}

/// A machine hashing one message.
#[derive(Debug)]
struct Chip {
    alg: HashAlg,

    /// First column of the machine in the trace.
    base: usize,

    /// Index of the public column marking the last round of each block.
    p_last: usize,

    /// Index of the first public column of the round constant, one column per limb.
    p_k: usize,

    /// Constraints of the bytes of message blocks:
    /// public selector column, index of the byte column in `win`, target.
    window_constraints: Vec<(usize, usize, Target)>,

    /// Constraints of the digest: public selector column, index of the digest byte, target.
    digest_constraints: Vec<(usize, usize, Target)>,
}

impl Chip {
    fn word_bits(&self) -> usize {
        self.alg.word_bits()
    }

    fn word_bytes(&self) -> usize {
        self.alg.word_bits() / 8
    }

    fn limbs(&self) -> usize {
        self.alg.word_bits() / 16
    }

    // Offsets of the columns relative to `base`.

    fn win(&self) -> usize {
        0
    }

    /// Bits of the word `index` (0, 1 or 2 for the words 0, 1 and 14) of the window.
    fn wb(&self, index: usize) -> usize {
        16 * self.word_bytes() + index * self.word_bits()
    }

    fn st(&self) -> usize {
        self.wb(3)
    }

    fn hs(&self) -> usize {
        self.st() + 8 * self.word_bits()
    }

    fn ca(&self) -> usize {
        self.hs() + 8 * self.limbs()
    }

    fn ce(&self) -> usize {
        self.ca() + 3 * self.limbs()
    }

    fn cw(&self) -> usize {
        self.ce() + 3 * self.limbs()
    }

    fn cx(&self) -> usize {
        self.cw() + 2 * self.limbs()
    }

    fn width(&self) -> usize {
        self.cx() + 6 * self.limbs()
    }

    /// Returns the column in `win` of the byte at `pos` of a message block.
    fn window_byte(&self, pos: usize) -> usize {
        let word_bytes = self.word_bytes();
        // Words are big-endian, the byte columns of a word are little-endian.
        self.win() + (pos / word_bytes) * word_bytes + (word_bytes - 1 - pos % word_bytes)
    }

    /// Writes the values of a round to a row of the trace.
    fn fill(&self, row: &mut [Val], round: &Round) {
        let row = &mut row[self.base..self.base + self.width()];
        let w = self.word_bits();
        let word_bytes = self.word_bytes();
        let limbs = self.limbs();
        let bit = |value: u64, i: usize| Val::from_bool((value >> i) & 1 == 1);

        for (i, word) in round.window.iter().enumerate() {
            for j in 0..word_bytes {
                row[self.win() + i * word_bytes + j] = Val::from_u64((word >> (8 * j)) & 0xff);
            }
        }
        for (index, word) in [0, 1, 14].into_iter().enumerate() {
            for i in 0..w {
                row[self.wb(index) + i] = bit(round.window[word], i);
            }
        }
        for k in 0..8 {
            for i in 0..w {
                row[self.st() + k * w + i] = bit(round.state[k], i);
            }
            for limb in 0..limbs {
                row[self.hs() + k * limbs + limb] =
                    Val::from_u64((round.chaining[k] >> (16 * limb)) & 0xffff);
            }
        }
        for limb in 0..limbs {
            for i in 0..3 {
                row[self.ca() + 3 * limb + i] = bit(round.carry_a[limb], i);
                row[self.ce() + 3 * limb + i] = bit(round.carry_e[limb], i);
            }
            for i in 0..2 {
                row[self.cw() + 2 * limb + i] = bit(round.carry_w[limb], i);
            }
            for (index, carries) in round.carry_x.iter().enumerate() {
                row[self.cx() + index * limbs + limb] = bit(carries[limb], 0);
            }
        }
    }

    /// Adds the constraints of the machine.
    fn eval<AB: AirBuilder<F = Val>>(
        &self,
        builder: &mut AB,
        cur: &[AB::Var],
        next: &[AB::Var],
        periodic: &[AB::Expr],
        link: usize,
    ) {
        let w = self.word_bits();
        let word_bytes = self.word_bytes();
        let limbs = self.limbs();
        let alg = self.alg;

        let c = |i: usize| -> AB::Expr { cur[self.base + i].into() };
        let n = |i: usize| -> AB::Expr { next[self.base + i].into() };
        let num = |value: u64| AB::Expr::from_u64(value);
        let target = |target: Target| -> AB::Expr {
            match target {
                Target::Const(byte) => AB::Expr::from_u8(byte),
                Target::Link(index) => cur[link + index].into(),
            }
        };
        // Sum of 16 bits given by `f`, starting with bit `16 * limb`.
        let limb_of = |f: &dyn Fn(usize) -> AB::Expr, limb: usize| -> AB::Expr {
            (0..16).fold(AB::Expr::ZERO, |acc, k| {
                acc + f(16 * limb + k) * num(1 << k)
            })
        };
        // Value of the carry consisting of `bits` bits per limb.
        let carry = |base: usize, bits: usize, limb: usize| -> AB::Expr {
            (0..bits).fold(AB::Expr::ZERO, |acc, k| {
                acc + c(base + bits * limb + k) * num(1 << k)
            })
        };
        let carry_in = |base: usize, bits: usize, limb: usize| -> AB::Expr {
            if limb == 0 {
                AB::Expr::ZERO
            } else {
                carry(base, bits, limb - 1)
            }
        };
        // 16-bit limb of a word of the window given as bytes.
        let window_limb = |row: &dyn Fn(usize) -> AB::Expr, word: usize, limb: usize| {
            let byte = self.win() + word * word_bytes + 2 * limb;
            row(byte) + row(byte + 1) * num(256)
        };

        let last = periodic[self.p_last].clone();
        let not_last = AB::Expr::ONE - last.clone();

        // All bits are bits.
        for i in self.wb(0)..self.hs() {
            builder.assert_bool(c(i));
        }
        for i in self.ca()..self.width() {
            builder.assert_bool(c(i));
        }

        // The words 0, 1 and 14 of the window consist of their bits.
        for (index, word) in [0, 1, 14].into_iter().enumerate() {
            for j in 0..word_bytes {
                let byte = (0..8).fold(AB::Expr::ZERO, |acc, k| {
                    acc + c(self.wb(index) + 8 * j + k) * num(1 << k)
                });
                builder.assert_eq(c(self.win() + word * word_bytes + j), byte);
            }
        }

        // The first row starts with the initial hash value.
        {
            let iv = alg.iv();
            let mut first = builder.when_first_row();
            for (k, word) in iv.iter().enumerate() {
                for i in 0..w {
                    first.assert_eq(
                        c(self.st() + k * w + i),
                        AB::Expr::from_bool((word >> i) & 1 == 1),
                    );
                }
                for limb in 0..limbs {
                    first.assert_eq(
                        c(self.hs() + k * limbs + limb),
                        num((word >> (16 * limb)) & 0xffff),
                    );
                }
            }
        }

        // Bits of the working variables.
        let var = |k: usize| {
            move |i: usize| -> AB::Expr { cur[self.base + self.st() + k * w + i].into() }
        };
        let next_var = |k: usize| {
            move |i: usize| -> AB::Expr { next[self.base + self.st() + k * w + i].into() }
        };
        let (a, b, cc, d, e, f, g, h) = (
            var(0),
            var(1),
            var(2),
            var(3),
            var(4),
            var(5),
            var(6),
            var(7),
        );
        let rot0 = alg.big_sigma0();
        let rot1 = alg.big_sigma1();
        let s0 = |i: usize| {
            xor3(
                a((i + rot0[0]) % w),
                a((i + rot0[1]) % w),
                a((i + rot0[2]) % w),
            )
        };
        let s1 = |i: usize| {
            xor3(
                e((i + rot1[0]) % w),
                e((i + rot1[1]) % w),
                e((i + rot1[2]) % w),
            )
        };
        let ch = |i: usize| g(i) + e(i) * (f(i) - g(i));
        let maj = |i: usize| {
            let (x, y, z) = (a(i), b(i), cc(i));
            x.clone() * y.clone() + x.clone() * z.clone() + y.clone() * z.clone()
                - (x * y * z).double()
        };

        // Bits of the functions of the message schedule.
        let small0 = alg.small_sigma0();
        let small1 = alg.small_sigma1();
        let schedule_bit = |index: usize, params: [usize; 3]| {
            move |i: usize| -> AB::Expr {
                let x = |i: usize| -> AB::Expr { cur[self.base + self.wb(index) + i].into() };
                let shifted = if i + params[2] < w {
                    x(i + params[2])
                } else {
                    AB::Expr::ZERO
                };
                xor3(x((i + params[0]) % w), x((i + params[1]) % w), shifted)
            }
        };
        let sigma0 = schedule_bit(1, small0);
        let sigma1 = schedule_bit(2, small1);

        {
            let mut transition = builder.when_transition();
            for limb in 0..limbs {
                // The round:
                // a' = h + S1(e) + Ch(e,f,g) + K + W + S0(a) + Maj(a,b,c), e' = d + h + S1 + Ch + K + W.
                // After the last round of a block, the hash value before the block is added.
                let t1 = limb_of(&h, limb)
                    + limb_of(&s1, limb)
                    + limb_of(&ch, limb)
                    + periodic[self.p_k + limb].clone()
                    + window_limb(&c, 0, limb);
                let t2 = limb_of(&s0, limb) + limb_of(&maj, limb);
                transition.assert_zero(
                    limb_of(&next_var(0), limb) + carry(self.ca(), 3, limb) * num(1 << 16)
                        - t1.clone()
                        - t2
                        - last.clone() * c(self.hs() + limb)
                        - carry_in(self.ca(), 3, limb),
                );
                transition.assert_zero(
                    limb_of(&next_var(4), limb) + carry(self.ce(), 3, limb) * num(1 << 16)
                        - limb_of(&d, limb)
                        - t1
                        - last.clone() * c(self.hs() + 4 * limbs + limb)
                        - carry_in(self.ce(), 3, limb),
                );

                // The other variables are copies of their predecessors.
                for (index, dst) in COPIED.into_iter().enumerate() {
                    let carries = self.cx() + index * limbs;
                    transition.assert_zero(
                        limb_of(&next_var(dst), limb) + c(carries + limb) * num(1 << 16)
                            - limb_of(&var(dst - 1), limb)
                            - last.clone() * c(self.hs() + dst * limbs + limb)
                            - carry_in(carries, 1, limb),
                    );
                }

                // The hash value before the block stays during the block;
                // the next block starts with the sum as hash value.
                for k in 0..8 {
                    let column = self.hs() + k * limbs + limb;
                    transition.assert_zero(not_last.clone() * (n(column) - c(column)));
                    transition
                        .assert_zero(last.clone() * (n(column) - limb_of(&next_var(k), limb)));
                }

                // The message schedule: W[t+16] = s1(W[t+14]) + W[t+9] + s0(W[t+1]) + W[t].
                transition.assert_zero(
                    not_last.clone()
                        * (window_limb(&n, 15, limb) + carry(self.cw(), 2, limb) * num(1 << 16)
                            - limb_of(&sigma1, limb)
                            - window_limb(&c, 9, limb)
                            - limb_of(&sigma0, limb)
                            - window_limb(&c, 0, limb)
                            - carry_in(self.cw(), 2, limb)),
                );
            }
            // The other words of the window move on. A new block starts with new words.
            for i in 0..15 * word_bytes {
                transition.assert_zero(
                    not_last.clone() * (n(self.win() + i) - c(self.win() + word_bytes + i)),
                );
            }
        }

        // Bytes of the message and of the digest.
        for (selector, column, byte_target) in &self.window_constraints {
            builder.assert_zero(periodic[*selector].clone() * (c(*column) - target(*byte_target)));
        }
        for (selector, index, byte_target) in &self.digest_constraints {
            let word = index / word_bytes;
            let first_bit = w - 8 * (index % word_bytes + 1);
            let byte = (0..8).fold(AB::Expr::ZERO, |acc, k| {
                acc + c(self.st() + word * w + first_bit + k) * num(1 << k)
            });
            builder.assert_zero(periodic[*selector].clone() * (byte - target(*byte_target)));
        }
    }
}

/// `x ^ y ^ z` for bits.
fn xor3<E: PrimeCharacteristicRing>(x: E, y: E, z: E) -> E {
    let pairs = x.clone() * y.clone() + y.clone() * z.clone() + x.clone() * z.clone();
    x.clone() + y.clone() + z.clone() - pairs.double() + (x * y * z).double().double()
}

/// The AIR for a [`Statement`].
#[derive(Debug)]
pub(crate) struct LinkedHashAir {
    outer: Chip,
    inner: Chip,

    /// First link column.
    link: usize,

    /// Number of link columns: the length of the digest of the inner message.
    link_len: usize,

    /// Number of rows of the trace.
    height: usize,

    /// Public columns.
    periodic: Vec<Vec<Val>>,
}

/// Collects the public columns.
struct Periodic {
    height: usize,
    columns: Vec<Vec<Val>>,

    /// Selector columns by the row they select.
    selectors: BTreeMap<usize, usize>,
}

impl Periodic {
    fn add(&mut self, f: impl Fn(usize) -> Val) -> usize {
        self.columns.push((0..self.height).map(f).collect());
        self.columns.len() - 1
    }

    fn selector(&mut self, row: usize) -> usize {
        if let Some(index) = self.selectors.get(&row) {
            return *index;
        }
        let index = self.add(|r| Val::from_bool(r == row));
        self.selectors.insert(row, index);
        index
    }

    /// Creates a machine hashing a message of `len` bytes
    /// whose bytes are constrained as given by `fixed`.
    fn chip(
        &mut self,
        alg: HashAlg,
        base: usize,
        len: usize,
        fixed: &BTreeMap<usize, Target>,
        digest: impl Fn(usize) -> Target,
    ) -> Chip {
        let rounds = alg.rounds();
        let k = alg.k();
        let p_last = self.add(|row| Val::from_bool(row % rounds == rounds - 1));
        let p_k = self.columns.len();
        for limb in 0..alg.word_bits() / 16 {
            self.add(|row| Val::from_u64((k[row % rounds] >> (16 * limb)) & 0xffff));
        }
        let mut chip = Chip {
            alg,
            base,
            p_last,
            p_k,
            window_constraints: Vec::new(),
            digest_constraints: Vec::new(),
        };

        let block_len = alg.block_len();
        let mut bytes = fixed.clone();
        for (i, byte) in alg.padding(len).into_iter().enumerate() {
            bytes.insert(len + i, Target::Const(byte));
        }
        for (pos, target) in bytes {
            let selector = self.selector(pos / block_len * rounds);
            chip.window_constraints
                .push((selector, chip.window_byte(pos % block_len), target));
        }

        // The row after the last block starts with the digest.
        let selector = self.selector(alg.num_blocks(len) * rounds);
        for index in 0..alg.digest_len() {
            chip.digest_constraints
                .push((selector, index, digest(index)));
        }
        chip
    }
}

impl LinkedHashAir {
    /// Creates the AIR for the statement, checking the statement.
    pub(crate) fn new(statement: &Statement) -> Result<Self> {
        let outer_alg = statement.outer_alg;
        let inner_alg = statement.inner_alg;
        let outer_len = statement.outer_len as usize;
        let inner_len = statement.inner_len as usize;
        let link_offset = statement.link_offset as usize;
        let link_len = inner_alg.digest_len();
        ensure!(outer_len <= MAX_OUTER_LEN, "Outer message is too long");
        ensure!(inner_len <= MAX_INNER_LEN, "Inner message is too long");
        ensure!(
            statement.outer_digest.len() == outer_alg.digest_len(),
            "Wrong length of the digest"
        );
        ensure!(
            link_offset
                .checked_add(link_len)
                .is_some_and(|end| end <= outer_len),
            "Link is not inside the outer message"
        );

        let mut outer_fixed = BTreeMap::new();
        for index in 0..link_len {
            outer_fixed.insert(link_offset + index, Target::Link(index));
        }
        for (pos, byte) in &statement.outer_fixed {
            ensure!(
                (*pos as usize) < outer_len,
                "Fixed byte outside of the outer message"
            );
            ensure!(
                outer_fixed
                    .insert(*pos as usize, Target::Const(*byte))
                    .is_none(),
                "Byte of the outer message is fixed twice"
            );
        }
        let mut inner_fixed = BTreeMap::new();
        for (pos, byte) in &statement.inner_fixed {
            ensure!(
                (*pos as usize) < inner_len,
                "Fixed byte outside of the inner message"
            );
            ensure!(
                inner_fixed
                    .insert(*pos as usize, Target::Const(*byte))
                    .is_none(),
                "Byte of the inner message is fixed twice"
            );
        }

        // One row more than the rounds: the digest is in the row after the last block.
        let height = (outer_alg.num_blocks(outer_len) * outer_alg.rounds())
            .max(inner_alg.num_blocks(inner_len) * inner_alg.rounds())
            + 1;
        let height = height.next_power_of_two().max(MIN_HEIGHT);

        let mut periodic = Periodic {
            height,
            columns: Vec::new(),
            selectors: BTreeMap::new(),
        };
        let outer_digest = statement.outer_digest.clone();
        let outer = periodic.chip(outer_alg, 0, outer_len, &outer_fixed, |index| {
            Target::Const(outer_digest[index])
        });
        let inner = periodic.chip(
            inner_alg,
            outer.width(),
            inner_len,
            &inner_fixed,
            Target::Link,
        );
        let link = inner.base + inner.width();

        Ok(Self {
            outer,
            inner,
            link,
            link_len,
            height,
            periodic: periodic.columns,
        })
    }

    /// Returns the trace for the messages.
    ///
    /// The trace satisfies the constraints if and only if the messages satisfy the statement.
    pub(crate) fn trace(&self, outer: &[u8], inner: &[u8]) -> RowMajorMatrix<Val> {
        let width = <Self as BaseAir<Val>>::width(self);
        let mut values = Val::zero_vec(width * self.height);

        let pad = |alg: HashAlg, msg: &[u8]| {
            let mut padded = msg.to_vec();
            padded.extend(alg.padding(msg.len()));
            padded
        };
        let (outer_rounds, _) = rounds(self.outer.alg, &pad(self.outer.alg, outer), self.height);
        let (inner_rounds, inner_digest) =
            rounds(self.inner.alg, &pad(self.inner.alg, inner), self.height);
        let link = digest_bytes(
            self.inner.alg,
            &inner_digest.expect("the trace is longer than the message"),
        );

        for (r, row) in values.chunks_mut(width).enumerate() {
            self.outer.fill(row, &outer_rounds[r]);
            self.inner.fill(row, &inner_rounds[r]);
            for (cell, byte) in row[self.link..].iter_mut().zip(&link) {
                *cell = Val::from_u8(*byte);
            }
        }
        RowMajorMatrix::new(values, width)
    }
}

impl BaseAir<Val> for LinkedHashAir {
    fn width(&self) -> usize {
        self.link + self.link_len
    }

    fn num_periodic_columns(&self) -> usize {
        self.periodic.len()
    }

    fn periodic_columns(&self) -> Cow<'_, [Vec<Val>]> {
        Cow::Borrowed(&self.periodic)
    }

    fn max_constraint_degree(&self) -> Option<usize> {
        // The message schedule: a public selector times the XOR of three bits.
        Some(4)
    }
}

impl<AB: AirBuilder<F = Val>> Air<AB> for LinkedHashAir {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let cur = main.current_slice();
        let next = main.next_slice();
        let periodic: Vec<AB::Expr> = builder
            .periodic_values()
            .iter()
            .map(|value| (*value).into())
            .collect();

        self.outer.eval(builder, cur, next, &periodic, self.link);
        self.inner.eval(builder, cur, next, &periodic, self.link);

        // The link is the same in all rows.
        let mut transition = builder.when_transition();
        for index in 0..self.link_len {
            transition.assert_eq(next[self.link + index], cur[self.link + index]);
        }
    }
}

//! Verification of ECDSA signatures on the curves used by electronic passports.
//!
//! Passports use curves the usual Rust crates do not implement (e.g. brainpoolP512r1),
//! and certificates often describe the curve by its parameters instead of by its name.
//! Signatures are therefore verified by generic arithmetic on short Weierstrass curves.
//! Only public data is processed, so the code does not need to be constant-time.
//!
//! Only curves from the built-in table are accepted, see [`super::curves`].

use std::sync::LazyLock;

use anyhow::{Result, bail, ensure};
use rsa::BigUint;

use super::curves::CURVES;

/// An elliptic curve `y^2 = x^3 + ax + b` over the field of `p` elements
/// with the base point `(gx, gy)` of prime order `n`.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Curve {
    pub name: &'static str,

    /// DER encoding of the object identifier naming the curve.
    pub oid: Vec<u8>,
    pub p: BigUint,
    pub a: BigUint,
    pub b: BigUint,
    pub gx: BigUint,
    pub gy: BigUint,
    pub n: BigUint,
}

static KNOWN_CURVES: LazyLock<Vec<Curve>> = LazyLock::new(|| {
    let num = |hex: &str| {
        BigUint::parse_bytes(hex.as_bytes(), 16).expect("curve parameters in the source are valid")
    };
    CURVES
        .iter()
        .map(|(name, oid, [p, a, b, gx, gy, n])| Curve {
            name,
            oid: hex::decode(oid).expect("object identifiers in the source are valid"),
            p: num(p),
            a: num(a),
            b: num(b),
            gx: num(gx),
            gy: num(gy),
            n: num(n),
        })
        .collect()
});

impl Curve {
    /// Returns the curve with the given object identifier.
    pub fn by_oid(oid: &[u8]) -> Result<&'static Curve> {
        KNOWN_CURVES
            .iter()
            .find(|curve| curve.oid == oid)
            .ok_or_else(|| anyhow::anyhow!("Unknown elliptic curve {}", hex::encode(oid)))
    }

    /// Returns the curve with the given parameters.
    ///
    /// `base` is the base point if it is given uncompressed.
    pub fn by_params(
        p: &BigUint,
        a: &BigUint,
        b: &BigUint,
        base: Option<(&BigUint, &BigUint)>,
        n: &BigUint,
    ) -> Result<&'static Curve> {
        KNOWN_CURVES
            .iter()
            .find(|curve| {
                curve.p == *p
                    && curve.a == *a
                    && curve.b == *b
                    && curve.n == *n
                    && base.is_none_or(|(gx, gy)| curve.gx == *gx && curve.gy == *gy)
            })
            .ok_or_else(|| anyhow::anyhow!("Unknown elliptic curve parameters"))
    }

    /// Length of a coordinate in bytes.
    pub fn coordinate_len(&self) -> usize {
        self.p.bits().div_ceil(8)
    }

    fn add(&self, x: &BigUint, y: &BigUint) -> BigUint {
        (x + y) % &self.p
    }

    fn sub(&self, x: &BigUint, y: &BigUint) -> BigUint {
        ((x + &self.p) - (y % &self.p)) % &self.p
    }

    fn mul(&self, x: &BigUint, y: &BigUint) -> BigUint {
        (x * y) % &self.p
    }

    fn is_on_curve(&self, x: &BigUint, y: &BigUint) -> bool {
        if *x >= self.p || *y >= self.p {
            return false;
        }
        let rhs = self.add(
            &self.add(&self.mul(&self.mul(x, x), x), &self.mul(&self.a, x)),
            &self.b,
        );
        self.mul(y, y) == rhs
    }

    fn double(&self, point: &Point) -> Point {
        let Point { x, y, z } = point;
        if point.is_infinity() || *y == BigUint::from(0u8) {
            return Point::infinity();
        }
        let y2 = self.mul(y, y);
        let s = self.mul(&BigUint::from(4u8), &self.mul(x, &y2));
        let z2 = self.mul(z, z);
        let m = self.add(
            &self.mul(&BigUint::from(3u8), &self.mul(x, x)),
            &self.mul(&self.a, &self.mul(&z2, &z2)),
        );
        let x3 = self.sub(&self.mul(&m, &m), &self.add(&s, &s));
        let y3 = self.sub(
            &self.mul(&m, &self.sub(&s, &x3)),
            &self.mul(&BigUint::from(8u8), &self.mul(&y2, &y2)),
        );
        let z3 = self.mul(&BigUint::from(2u8), &self.mul(y, z));
        Point {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    fn add_points(&self, p1: &Point, p2: &Point) -> Point {
        if p1.is_infinity() {
            return p2.clone();
        }
        if p2.is_infinity() {
            return p1.clone();
        }
        let z1z1 = self.mul(&p1.z, &p1.z);
        let z2z2 = self.mul(&p2.z, &p2.z);
        let u1 = self.mul(&p1.x, &z2z2);
        let u2 = self.mul(&p2.x, &z1z1);
        let s1 = self.mul(&p1.y, &self.mul(&z2z2, &p2.z));
        let s2 = self.mul(&p2.y, &self.mul(&z1z1, &p1.z));
        if u1 == u2 {
            return if s1 == s2 {
                self.double(p1)
            } else {
                Point::infinity()
            };
        }
        let h = self.sub(&u2, &u1);
        let r = self.sub(&s2, &s1);
        let h2 = self.mul(&h, &h);
        let h3 = self.mul(&h2, &h);
        let u1h2 = self.mul(&u1, &h2);
        let x3 = self.sub(&self.sub(&self.mul(&r, &r), &h3), &self.add(&u1h2, &u1h2));
        let y3 = self.sub(&self.mul(&r, &self.sub(&u1h2, &x3)), &self.mul(&s1, &h3));
        let z3 = self.mul(&h, &self.mul(&p1.z, &p2.z));
        Point {
            x: x3,
            y: y3,
            z: z3,
        }
    }

    fn mul_point(&self, scalar: &BigUint, point: &Point) -> Point {
        let mut result = Point::infinity();
        for i in (0..scalar.bits()).rev() {
            result = self.double(&result);
            if (scalar >> i) & BigUint::from(1u8) == BigUint::from(1u8) {
                result = self.add_points(&result, point);
            }
        }
        result
    }

    /// Returns the affine x coordinate of a point that is not the point at infinity.
    fn affine_x(&self, point: &Point) -> BigUint {
        // The inverse by Fermat's little theorem; `p` is prime.
        let z_inv = point.z.modpow(&(&self.p - BigUint::from(2u8)), &self.p);
        self.mul(&point.x, &self.mul(&z_inv, &z_inv))
    }

    /// Verifies the ECDSA signature `(r, s)` of the hash `digest`
    /// with the public key given as uncompressed point `04 || x || y`.
    pub fn verify(&self, public_key: &[u8], digest: &[u8], r: &[u8], s: &[u8]) -> Result<()> {
        let len = self.coordinate_len();
        let coordinates = match public_key.split_first() {
            Some((4, coordinates)) if coordinates.len() == 2 * len => coordinates,
            _ => bail!("Public key is not an uncompressed point of {}", self.name),
        };
        let (qx, qy) = coordinates.split_at(len);
        let qx = BigUint::from_bytes_be(qx);
        let qy = BigUint::from_bytes_be(qy);
        ensure!(
            self.is_on_curve(&qx, &qy),
            "Public key is not on {}",
            self.name
        );
        let zero = BigUint::from(0u8);
        let r = BigUint::from_bytes_be(r);
        let s = BigUint::from_bytes_be(s);
        ensure!(
            r > zero && r < self.n && s > zero && s < self.n,
            "Signature is out of range"
        );

        // The leftmost bits of the hash, as many as the order has.
        let mut e = BigUint::from_bytes_be(digest);
        let digest_bits = digest.len() * 8;
        if digest_bits > self.n.bits() {
            e >>= digest_bits - self.n.bits();
        }

        // The inverse by Fermat's little theorem; `n` is prime.
        let w = s.modpow(&(&self.n - BigUint::from(2u8)), &self.n);
        let u1 = (&e * &w) % &self.n;
        let u2 = (&r * &w) % &self.n;
        let g = Point::affine(self.gx.clone(), self.gy.clone());
        let q = Point::affine(qx, qy);
        let point = self.add_points(&self.mul_point(&u1, &g), &self.mul_point(&u2, &q));
        if point.is_infinity() || self.affine_x(&point) % &self.n != r {
            bail!("Signature is not valid");
        }
        Ok(())
    }
}

/// A point in Jacobian coordinates: `(x / z^2, y / z^3)`, the point at infinity has `z = 0`.
#[derive(Debug, Clone)]
struct Point {
    x: BigUint,
    y: BigUint,
    z: BigUint,
}

impl Point {
    fn infinity() -> Self {
        Self {
            x: BigUint::from(1u8),
            y: BigUint::from(1u8),
            z: BigUint::from(0u8),
        }
    }

    fn affine(x: BigUint, y: BigUint) -> Self {
        Self {
            x,
            y,
            z: BigUint::from(1u8),
        }
    }

    fn is_infinity(&self) -> bool {
        self.z == BigUint::from(0u8)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_curves_are_consistent() {
        assert_eq!(KNOWN_CURVES.len(), 9);
        for curve in KNOWN_CURVES.iter() {
            assert!(curve.is_on_curve(&curve.gx, &curve.gy), "{}", curve.name);
            // The base point has the order `n`.
            let g = Point::affine(curve.gx.clone(), curve.gy.clone());
            assert!(
                curve.mul_point(&curve.n, &g).is_infinity(),
                "{}",
                curve.name
            );
            assert!(
                !curve
                    .mul_point(&(&curve.n - BigUint::from(1u8)), &g)
                    .is_infinity()
            );
            assert_eq!(Curve::by_oid(&curve.oid).unwrap(), curve);
            assert_eq!(
                Curve::by_params(
                    &curve.p,
                    &curve.a,
                    &curve.b,
                    Some((&curve.gx, &curve.gy)),
                    &curve.n
                )
                .unwrap(),
                curve
            );
            assert!(
                Curve::by_params(
                    &curve.p,
                    &curve.a,
                    &curve.b,
                    Some((&curve.gy, &curve.gx)),
                    &curve.n
                )
                .is_err()
            );
        }
        assert!(Curve::by_oid(&[1, 2, 3]).is_err());
    }

    #[test]
    fn test_group_law() {
        let curve = Curve::by_oid(&hex::decode("2b2403030208010107").unwrap()).unwrap();
        assert_eq!(curve.name, "brainpoolP256r1");
        let g = Point::affine(curve.gx.clone(), curve.gy.clone());
        // 2G + 3G = 5G, G + G = 2G, G + (-G) = 0
        let g2 = curve.mul_point(&BigUint::from(2u8), &g);
        let g3 = curve.mul_point(&BigUint::from(3u8), &g);
        let g5 = curve.mul_point(&BigUint::from(5u8), &g);
        assert_eq!(
            curve.affine_x(&curve.add_points(&g2, &g3)),
            curve.affine_x(&g5)
        );
        assert_eq!(
            curve.affine_x(&curve.add_points(&g, &g)),
            curve.affine_x(&g2)
        );
        let minus_g = Point::affine(curve.gx.clone(), &curve.p - &curve.gy);
        assert!(curve.add_points(&g, &minus_g).is_infinity());
        assert!(curve.add_points(&g, &Point::infinity()).x.eq(&curve.gx));
    }
}

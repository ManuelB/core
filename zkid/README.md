# zkid: proof of identity with a driver's license for OpenPGP keys

- `statement`: parsing and checking of the signed PDF417 barcode of Virginia cards,
  the public claim of a proof.
- `stark`: zero-knowledge proof (STARK, Plonky3) with a circuit of its own
  that the barcode is signed by the Virginia DMV; discloses name and expiration date only.

The core uses it in `src/identity_proof.rs`.

//! Creates and verifies a proof for a barcode in a file, for trying out a card.
//!
//! Prints times and sizes only, no data of the card:
//! `cargo run --release -p zkid-stark --example check -- <barcode.bin>`

use std::time::Instant;

fn main() {
    let path = std::env::args().nth(1).expect("usage: check <barcode.bin>");
    let barcode = std::fs::read(path).expect("cannot read the file");
    let fingerprint = [0x5a; 20];

    let start = Instant::now();
    let proof = match zkid_stark::prove(&barcode, &fingerprint) {
        Ok((proof, _claim)) => proof,
        Err(err) => {
            println!("not usable: {err}");
            std::process::exit(1);
        }
    };
    println!(
        "proof created in {:?}, {} bytes",
        start.elapsed(),
        proof.len()
    );

    let start = Instant::now();
    match zkid_stark::verify(&proof) {
        Ok(_claim) => println!("proof verified in {:?}", start.elapsed()),
        Err(err) => {
            println!("proof does not verify: {err}");
            std::process::exit(1);
        }
    }
}

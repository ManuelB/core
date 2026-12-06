#!/usr/bin/env python3
"""Generates tables for the passport module of the core:
elliptic curves (from OpenSSL) and country codes (from the iso-codes package)."""
import json
import re
import subprocess
import sys

out_dir = sys.argv[1]

CURVES = [
    ("secp224r1", "1.3.132.0.33"),
    ("prime256v1", "1.2.840.10045.3.1.7"),
    ("secp384r1", "1.3.132.0.34"),
    ("secp521r1", "1.3.132.0.35"),
    ("brainpoolP224r1", "1.3.36.3.3.2.8.1.1.5"),
    ("brainpoolP256r1", "1.3.36.3.3.2.8.1.1.7"),
    ("brainpoolP320r1", "1.3.36.3.3.2.8.1.1.9"),
    ("brainpoolP384r1", "1.3.36.3.3.2.8.1.1.11"),
    ("brainpoolP512r1", "1.3.36.3.3.2.8.1.1.13"),
]


def oid_der(oid):
    parts = [int(x) for x in oid.split(".")]
    body = [parts[0] * 40 + parts[1]]
    for part in parts[2:]:
        chunk = [part & 0x7F]
        part >>= 7
        while part:
            chunk.append((part & 0x7F) | 0x80)
            part >>= 7
        body.extend(reversed(chunk))
    return bytes(body).hex()


def curve_params(name):
    der = subprocess.run(
        ["openssl", "ecparam", "-name", name, "-param_enc", "explicit", "-outform", "DER", "-noout"],
        capture_output=True,
    )
    der = subprocess.run(
        ["openssl", "ecparam", "-name", name, "-param_enc", "explicit", "-outform", "DER"],
        capture_output=True,
        check=True,
    ).stdout
    text = subprocess.run(
        ["openssl", "asn1parse", "-inform", "DER"], input=der, capture_output=True, check=True
    ).stdout.decode()
    ints = re.findall(r"INTEGER\s+:([0-9A-F]+)", text)
    octets = re.findall(r"OCTET STRING\s+\[HEX DUMP\]:([0-9A-F]+)", text)
    # version, p, order, cofactor; a, b, generator
    assert ints[0] == "01", ints
    p, n, cofactor = ints[1], ints[2], ints[3]
    assert cofactor == "01"
    a, b, g = octets[0], octets[1], octets[2]
    assert g.startswith("04")
    size = (len(g) - 2) // 2
    return p, a, b, g[2 : 2 + size], g[2 + size :], n


with open(f"{out_dir}/curves.rs", "w") as f:
    f.write(
        "//! Parameters of the elliptic curves used by electronic passports.\n"
        "//!\n"
        "//! Generated from the curves built into OpenSSL by `scripts/gen-passport-tables.py`.\n\n"
        "/// Name, DER-encoded object identifier and the parameters\n"
        "/// `p`, `a`, `b`, `Gx`, `Gy` and `n` of a curve `y^2 = x^3 + ax + b` over the field of `p` elements\n"
        "/// with the base point `G` of prime order `n`, as big-endian hex numbers.\n"
        "pub(crate) const CURVES: &[(&str, &str, [&str; 6])] = &[\n"
    )
    for name, oid in CURVES:
        params = curve_params(name)
        f.write(f'    (\n        "{name}",\n        "{oid_der(oid)}",\n        [\n')
        for param in params:
            f.write(f'            "{param}",\n')
        f.write("        ],\n    ),\n")
    f.write("];\n")

countries = json.load(open("/usr/share/iso-codes/json/iso_3166-1.json"))["3166-1"]
pairs = sorted((c["alpha_3"], c["alpha_2"]) for c in countries)
assert len(pairs) > 240 and ("DEU", "DE") in pairs
with open(f"{out_dir}/countries.rs", "w") as f:
    f.write(
        "//! Country codes of ISO 3166-1.\n"
        "//!\n"
        "//! Generated from the Debian package `iso-codes` by `scripts/gen-passport-tables.py`.\n\n"
        "/// Three-letter codes as used in the machine readable zone of travel documents\n"
        "/// and the two-letter codes used in certificates.\n"
        "pub(crate) const ALPHA3_TO_ALPHA2: &[(&str, &str)] = &[\n"
    )
    for alpha3, alpha2 in pairs:
        f.write(f'    ("{alpha3}", "{alpha2}"),\n')
    f.write("];\n")
print("ok", len(pairs))

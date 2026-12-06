#!/usr/bin/env python3
"""Generates the passports of the fictional state Utopia used by the tests of `src/passport`.

For each kind of signature, a country signing certification authority (CSCA),
a document signer and the files of a passport are created with OpenSSL:

    csca-<kind>.der   certificate of the CSCA, trusted by the tests only
    dg1-<kind>.bin    data group 1 of the passport, the machine readable zone
    sod-<kind>.bin    document security object of the passport

The private keys are thrown away: run the script again to get new passports.

Usage: scripts/gen-passport-test-data.py test-data/passport
"""
import hashlib
import os
import subprocess
import sys
import tempfile

out_dir = sys.argv[1]
os.makedirs(out_dir, exist_ok=True)


def run(*args):
    subprocess.run(args, check=True, capture_output=True)


def tlv(tag, value):
    if len(value) < 0x80:
        length = bytes([len(value)])
    else:
        encoded = len(value).to_bytes(4, "big").lstrip(b"\0")
        length = bytes([0x80 | len(encoded)]) + encoded
    return bytes([tag]) + length + value


HASH_OIDS = {
    "sha256": bytes.fromhex("608648016503040201"),
    "sha512": bytes.fromhex("608648016503040203"),
}


def lds_security_object(hash_name, data_groups):
    """LDSSecurityObject ::= SEQUENCE { version, hashAlgorithm, dataGroupHashValues }"""
    hashes = b"".join(
        tlv(0x30, tlv(0x02, bytes([number])) + tlv(0x04, hashlib.new(hash_name, data).digest()))
        for number, data in data_groups
    )
    algorithm = tlv(0x30, tlv(0x06, HASH_OIDS[hash_name]) + b"\x05\x00")
    return tlv(0x30, tlv(0x02, b"\0") + algorithm + tlv(0x30, hashes))


def passport(kind, line1, line2, hash_name, key_args, csca_sign_args, dsc_sign_args, cms_args):
    assert len(line1) == 44 and len(line2) == 44
    dg1 = bytes.fromhex("615b5f1f58") + (line1 + line2).encode()
    # The other data groups (photo, keys of the chip) are not part of the tests.
    data_groups = [(1, dg1), (2, os.urandom(2000)), (14, os.urandom(300))]
    with tempfile.TemporaryDirectory() as tmp:
        path = lambda name: os.path.join(tmp, name)
        run("openssl", "req", "-x509", "-newkey", *key_args["csca"], "-nodes",
            "-keyout", path("csca.key"), "-out", path("csca.pem"), "-days", "9000",
            "-subj", "/C=UT/O=Utopia Test/CN=CSCA Utopia Test " + kind,
            "-addext", "basicConstraints=critical,CA:TRUE", *csca_sign_args)
        run("openssl", "req", "-new", "-newkey", *key_args["dsc"], "-nodes",
            "-keyout", path("dsc.key"), "-out", path("dsc.csr"),
            "-subj", "/C=UT/O=Utopia Test/CN=Document Signer Utopia Test " + kind)
        run("openssl", "x509", "-req", "-in", path("dsc.csr"), "-CA", path("csca.pem"),
            "-CAkey", path("csca.key"), "-set_serial", "4711", "-days", "8000",
            "-out", path("dsc.pem"), *dsc_sign_args)
        with open(path("lds.bin"), "wb") as f:
            f.write(lds_security_object(hash_name, data_groups))
        run("openssl", "cms", "-sign", "-binary", "-nodetach", "-nosmimecap",
            "-in", path("lds.bin"), "-outform", "DER", "-out", path("sod.cms"),
            "-signer", path("dsc.pem"), "-inkey", path("dsc.key"),
            "-econtent_type", "2.23.136.1.1.1", *cms_args)
        run("openssl", "x509", "-in", path("csca.pem"), "-outform", "DER",
            "-out", os.path.join(out_dir, f"csca-{kind}.der"))
        with open(path("sod.cms"), "rb") as f:
            sod = tlv(0x77, f.read())
    with open(os.path.join(out_dir, f"sod-{kind}.bin"), "wb") as f:
        f.write(sod)
    with open(os.path.join(out_dir, f"dg1-{kind}.bin"), "wb") as f:
        f.write(dg1)


# Like German passports: ECDSA on Brainpool curves given by their parameters.
passport(
    "ecdsa",
    "P<UTOERIKSSON<<ANNA<MARIA<<<<<<<<<<<<<<<<<<<",
    "L898902C36UTO7408122F9912319ZE184226B<<<<<10",
    "sha256",
    {
        "csca": ["ec", "-pkeyopt", "ec_paramgen_curve:brainpoolP384r1", "-pkeyopt", "ec_param_enc:explicit"],
        "dsc": ["ec", "-pkeyopt", "ec_paramgen_curve:brainpoolP256r1", "-pkeyopt", "ec_param_enc:explicit"],
    },
    ["-sha384"],
    ["-sha384"],
    ["-md", "sha256"],
)

# RSA with PSS padding and SHA-512.
passport(
    "rsa",
    "P<UTOMUSTERMANN<<ERIKA".ljust(44, "<"),
    "C01X00T478UTO6408125F9910318".ljust(43, "<") + "4",
    "sha512",
    {"csca": ["rsa:3072"], "dsc": ["rsa:2048"]},
    ["-sha256", "-sigopt", "rsa_padding_mode:pss", "-sigopt", "rsa_pss_saltlen:32"],
    ["-sha256", "-sigopt", "rsa_padding_mode:pss", "-sigopt", "rsa_pss_saltlen:32"],
    ["-md", "sha512", "-keyopt", "rsa_padding_mode:pss", "-keyopt", "rsa_pss_saltlen:64"],
)
print("ok")

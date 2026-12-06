use deltachat::passport::PassportAttestation;
use serde::Serialize;
use typescript_type_def::TypeDef;

/// What a passport that certifies an OpenPGP key tells about the holder.
#[derive(Serialize, TypeDef, schemars::JsonSchema)]
#[serde(rename = "PassportAttestation", rename_all = "camelCase")]
pub struct JsonrpcPassportAttestation {
    /// Upper-case hex fingerprint of the certified OpenPGP key.
    pub fingerprint: String,

    /// Two-letter code of the country that issued the passport, e.g. "DE".
    pub country: String,

    /// Issuing state as in the machine readable zone of the passport, e.g. "D" or "FRA".
    pub issuing_state: String,

    /// Surname as in the machine readable zone: upper-case, transliterated.
    pub surname: String,

    /// Given names as in the machine readable zone, possibly truncated.
    pub given_names: String,

    /// Timestamp of the creation as stated by the creator.
    pub created: i64,

    /// Timestamp when the attestation expires:
    /// the end of the month the passport expires in.
    pub expires: i64,
}

impl From<PassportAttestation> for JsonrpcPassportAttestation {
    fn from(attestation: PassportAttestation) -> Self {
        let PassportAttestation {
            fingerprint,
            country,
            issuing_state,
            surname,
            given_names,
            created,
            expires,
        } = attestation;
        Self {
            fingerprint,
            country,
            issuing_state,
            surname,
            given_names,
            created,
            expires,
        }
    }
}

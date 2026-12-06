//! Data group 1 of an electronic passport: the machine readable zone (MRZ), ICAO Doc 9303 part 4.
//!
//! Passports have the format TD3: two lines of 44 characters.
//!
//! ```text
//! P<UTOERIKSSON<<ANNA<MARIA<<<<<<<<<<<<<<<<<<<
//! L898902C36UTO7408122F1204159ZE184226B<<<<<10
//! ```
//!
//! The first line contains the document type, the issuing state and the name,
//! the second line the document number, nationality, date of birth, sex,
//! date of expiry and optional data, with check digits.

use anyhow::{Context as _, Result, ensure};
use chrono::NaiveDate;

use super::countries::ALPHA3_TO_ALPHA2;

/// Length of data group 1 of a passport.
pub(crate) const DG1_LEN: usize = 93;

/// Tags and lengths data group 1 of a passport starts with: `61 5B 5F1F 58`.
pub(crate) const DG1_HEADER: [u8; 5] = [0x61, 0x5b, 0x5f, 0x1f, 0x58];

/// Length of the first line of the MRZ.
const LINE_LEN: usize = 44;

/// Position of the year and the month of the date of expiry (`YYMM` of `YYMMDD`) in the MRZ.
const EXPIRY: std::ops::Range<usize> = 65..69;

/// Number of characters of the MRZ an attestation discloses:
/// the first line and the year and the month of the expiry.
pub(crate) const DISCLOSED_LEN: usize = LINE_LEN + 4;

/// Returns the positions in data group 1 of the bytes an attestation discloses,
/// in the order of [`disclosed_of_dg1`], following the header.
pub(crate) fn disclosed_positions() -> impl Iterator<Item = usize> {
    (0..LINE_LEN)
        .chain(EXPIRY)
        .map(|pos| DG1_HEADER.len() + pos)
}

/// Returns the characters of the MRZ an attestation discloses.
pub(crate) fn disclosed_of_dg1(dg1: &[u8]) -> Result<Vec<u8>> {
    ensure!(
        dg1.len() == DG1_LEN && dg1.starts_with(&DG1_HEADER),
        "Data group 1 is not the machine readable zone of a passport"
    );
    disclosed_positions()
        .map(|pos| dg1.get(pos).copied().context("Data group 1 is too short"))
        .collect()
}

/// What an attestation discloses of a passport.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Disclosed {
    /// Issuing state or organization as in the MRZ without filler characters, e.g. `D` or `UTO`.
    pub issuing_state: String,

    /// Two-letter country code of the issuing state as used in certificates, e.g. `DE`.
    pub country: String,

    /// Primary identifier of the holder, e.g. `ERIKSSON`.
    pub surname: String,

    /// Secondary identifier of the holder, e.g. `ANNA MARIA`.
    /// The MRZ may contain a part of the names only.
    pub given_names: String,

    /// Timestamp of the end of the month the passport expires in.
    pub expires: i64,
}

/// Interprets the disclosed characters of the MRZ, see [`disclosed_of_dg1`].
pub(crate) fn parse_disclosed(disclosed: &[u8]) -> Result<Disclosed> {
    ensure!(
        disclosed.len() == DISCLOSED_LEN,
        "Wrong number of characters"
    );
    ensure!(
        disclosed
            .iter()
            .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || *c == b'<'),
        "Invalid characters in the machine readable zone"
    );
    // All characters are ASCII: bytes are characters.
    let part = |range: std::ops::Range<usize>| -> Result<&str> {
        let bytes = disclosed.get(range).context("Wrong number of characters")?;
        Ok(std::str::from_utf8(bytes)?)
    };
    ensure!(
        disclosed.first() == Some(&b'P'),
        "Document is not a passport"
    );

    let issuing_state = part(2..5)?.trim_end_matches('<').to_string();
    ensure!(
        !issuing_state.is_empty() && issuing_state.bytes().all(|c| c.is_ascii_uppercase()),
        "Invalid issuing state"
    );
    let country = country_of_issuing_state(&issuing_state)
        .with_context(|| format!("Unknown issuing state {issuing_state}"))?
        .to_string();

    let name = part(5..LINE_LEN)?.trim_end_matches('<');
    let (surname, given_names) = name.split_once("<<").unwrap_or((name, ""));
    let words = |part: &str| {
        part.split('<')
            .filter(|word| !word.is_empty())
            .collect::<Vec<_>>()
            .join(" ")
    };
    let surname = words(surname);
    ensure!(!surname.is_empty(), "No name in the machine readable zone");

    let year = part(LINE_LEN..LINE_LEN + 2)?;
    let month = part(LINE_LEN + 2..LINE_LEN + 4)?;
    ensure!(
        year.bytes()
            .chain(month.bytes())
            .all(|c| c.is_ascii_digit()),
        "Invalid date of expiry"
    );
    let year: i32 = 2000 + year.parse::<i32>()?;
    let month: u32 = month.parse()?;
    // The passport is valid until a day of this month: let it count to the end of the month.
    let (next_year, next_month) = if month == 12 {
        (year + 1, 1)
    } else {
        (year, month + 1)
    };
    let expires = NaiveDate::from_ymd_opt(next_year, next_month, 1)
        .and_then(|date| date.and_hms_opt(0, 0, 0))
        .context("Invalid date of expiry")?
        .and_utc()
        .timestamp();

    Ok(Disclosed {
        issuing_state,
        country,
        surname,
        given_names: words(given_names),
        expires,
    })
}

/// Returns the two-letter country code used in the certificates of an issuing state
/// given by its code in the MRZ.
fn country_of_issuing_state(issuing_state: &str) -> Option<&'static str> {
    // Codes of ICAO Doc 9303 part 3 that are not part of ISO 3166-1.
    match issuing_state {
        // Germany
        "D" => return Some("DE"),
        // British passports of other kinds than "British citizen"
        "GBD" | "GBN" | "GBO" | "GBP" | "GBS" => return Some("GB"),
        // Kosovo
        "RKS" => return Some("KS"),
        // European Union, United Nations
        "EUE" => return Some("EU"),
        "UNO" | "UNA" => return Some("UN"),
        // Utopia, the state of the specimens of ICAO, issues the passports of the tests.
        #[cfg(test)]
        "UTO" => return Some("UT"),
        _ => {}
    }
    ALPHA3_TO_ALPHA2
        .iter()
        .find(|(alpha3, _)| *alpha3 == issuing_state)
        .map(|(_, alpha2)| *alpha2)
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(crate) fn dg1(line1: &str, line2: &str) -> Vec<u8> {
        assert_eq!(line1.len(), 44);
        assert_eq!(line2.len(), 44);
        let mut dg1 = DG1_HEADER.to_vec();
        dg1.extend(line1.bytes());
        dg1.extend(line2.bytes());
        dg1
    }

    #[test]
    fn test_disclosed() -> Result<()> {
        // Specimen of ICAO Doc 9303.
        let dg1 = dg1(
            "P<UTOERIKSSON<<ANNA<MARIA<<<<<<<<<<<<<<<<<<<",
            "L898902C36UTO7408122F1204159ZE184226B<<<<<10",
        );
        let disclosed = disclosed_of_dg1(&dg1)?;
        assert_eq!(
            disclosed,
            b"P<UTOERIKSSON<<ANNA<MARIA<<<<<<<<<<<<<<<<<<<1204"
        );
        // Neither the document number nor the date of birth are disclosed.
        assert_eq!(disclosed_positions().count(), DISCLOSED_LEN);
        assert!(disclosed_positions().all(|pos| !(5 + 44..5 + 65).contains(&pos)));

        let parsed = parse_disclosed(&disclosed)?;
        assert_eq!(parsed.issuing_state, "UTO");
        assert_eq!(parsed.surname, "ERIKSSON");
        assert_eq!(parsed.given_names, "ANNA MARIA");
        // Unknown states are refused.
        assert!(parse_disclosed(b"P<XXAMUSTERMANN<<ERIKA<<<<<<<<<<<<<<<<<<<<<<3112").is_err());

        let parsed = parse_disclosed(b"P<D<<MUSTERMANN<<ERIKA<<<<<<<<<<<<<<<<<<<<<<3112")?;
        assert_eq!(parsed.issuing_state, "D");
        assert_eq!(parsed.country, "DE");
        assert_eq!(parsed.surname, "MUSTERMANN");
        assert_eq!(parsed.given_names, "ERIKA");
        // 2032-01-01 00:00:00 UTC
        assert_eq!(parsed.expires, 1956528000);

        let parsed = parse_disclosed(b"PPFRAVAN<DER<BERG<<ANNA<MARIA<LUISE<<<<<<<<<2702")?;
        assert_eq!(parsed.country, "FR");
        assert_eq!(parsed.surname, "VAN DER BERG");
        assert_eq!(parsed.given_names, "ANNA MARIA LUISE");
        // 2027-03-01 00:00:00 UTC
        assert_eq!(parsed.expires, 1803859200);

        // A name without given names fills the line.
        let parsed = parse_disclosed(b"P<GBDABCDEFGHIJKLMNOPQRSTUVWXYZABCDEFGHIJKLM2702")?;
        assert_eq!(parsed.country, "GB");
        assert_eq!(parsed.given_names, "");

        // Not a passport, invalid characters, invalid dates.
        assert!(parse_disclosed(b"I<D<<MUSTERMANN<<ERIKA<<<<<<<<<<<<<<<<<<<<<<3112").is_err());
        assert!(parse_disclosed(b"P<D<<MUSTERMANN<<erika<<<<<<<<<<<<<<<<<<<<<<3112").is_err());
        assert!(parse_disclosed(b"P<D<<MUSTERMANN<<ERIKA<<<<<<<<<<<<<<<<<<<<<<3113").is_err());
        assert!(parse_disclosed(b"P<D<<MUSTERMANN<<ERIKA<<<<<<<<<<<<<<<<<<<<<<31<2").is_err());
        assert!(parse_disclosed(b"P<<<<MUSTERMANN<<ERIKA<<<<<<<<<<<<<<<<<<<<<<3112").is_err());
        assert!(parse_disclosed(b"P<D<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<<3112").is_err());
        assert!(parse_disclosed(b"P<D<<MUSTERMANN").is_err());

        assert!(disclosed_of_dg1(&dg1[1..]).is_err());
        let mut other = dg1.clone();
        other[1] = 0x5d;
        assert!(disclosed_of_dg1(&other).is_err());
        Ok(())
    }
}

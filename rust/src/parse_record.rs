// Checked against ThorIndexCache. A filename selects a candidate only.
use crate::digest::sha256;

const MAGIC: &[u8] = b"thor-syntax-2\0";

pub(crate) fn seal(fields: [&[u8]; 3], payload: &[u8]) -> Vec<u8> {
    let mut record = Vec::with_capacity(
        MAGIC.len() + 24 + fields.iter().map(|f| f.len()).sum::<usize>() + payload.len() + 64,
    );
    record.extend_from_slice(MAGIC);
    for field in fields {
        record.extend_from_slice(&(field.len() as u64).to_le_bytes());
        record.extend_from_slice(field);
    }
    record.extend_from_slice(payload);
    let digest = sha256(&record);
    record.extend_from_slice(digest.as_bytes());
    record
}

pub(crate) fn open<'a>(fields: [&[u8]; 3], record: &'a [u8]) -> Option<&'a [u8]> {
    let (body, checksum) = record.split_at_checked(record.len().checked_sub(64)?)?;
    let mut rest = body.strip_prefix(MAGIC)?;
    for field in fields {
        rest = rest.strip_prefix(&(field.len() as u64).to_le_bytes())?;
        rest = rest.strip_prefix(field)?;
    }
    if checksum != sha256(body).as_bytes() {
        return None;
    }
    Some(rest)
}

//! SDK result ownership shared by the lifetime lint and executable proof.
//! The caller resolves the package identity before applying the contract.
/// The outer slice is owned. Each element borrows its bytes from argument
/// zero. Remaining required arguments are read synchronously.
pub(crate) fn split_text_arity(package: &str, member: &str) -> Option<usize> {
    if package == "thor:basic" && member == "split" {
        return Some(2);
    }
    if package != "core:strings" {
        return None;
    }
    match member {
        "fields" | "split_lines" => Some(1),
        "split" => Some(2),
        "split_n" => Some(3),
        _ => None,
    }
}

pub(crate) fn basic_parser(name: &str) -> bool {
    matches!(
        name,
        "_f32"
            | "_f64"
            | "_bool"
            | "_int"
            | "_uint"
            | "_i8"
            | "_u8"
            | "_i16"
            | "_u16"
            | "_i32"
            | "_u32"
            | "_i64"
            | "_u64"
            | "_i128"
            | "_u128"
    )
}

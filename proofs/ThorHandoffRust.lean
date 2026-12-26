import ThorHandoffProgram

/- The native checker uses the same narrow byte cursor as the closed
   file reader. Generate every write from the programs interpreted in
   ThorHandoffProgram. The control skeleton is a reviewed Rust idiom. -/
namespace ThorHandoffRust
open ThorScalarRust (statements statement header exit)
open ThorHandoffProgram

def literal (s : String) : String :=
  "b\"" ++ String.ofList (s.toList.flatMap fun c =>
    if c == '\n' then ['\\','n'] else if c == '"' || c == '\\' then ['\\',c] else [c]) ++ "\""

def table := String.ofList (parts.flatMap fun bs =>
    "        b\"".toList ++ (bs.flatMap fun b =>
      let c := Char.ofNat b.toNat
      if c == '\n' then ['\\','n'] else if c == '"' || c == '\\' then ['\\',c] else [c]) ++ "\",\n".toList)

def emit : Part → String
  | .bytes s => "    out.extend_from_slice(" ++ literal s ++ ");\n"
  | .prefixName => "    out.extend_from_slice(prefix);\n"
  | .param => "    out.extend_from_slice(file.param);\n"
  | .site a b => "    out.extend_from_slice(if library { " ++ literal a ++ " } else { " ++ literal b ++ " });\n"
  | .qualify => r###"    if qualified {
        out.extend_from_slice(prefix);
        out.extend_from_slice(b"builtin.");
    }
"###
  | .validator => "    const PARTS: &[&[u8]] = &[\n" ++ table ++
    r###"    ];
    for (i, part) in PARTS.iter().enumerate() {
        if i != 0 {
            out.extend_from_slice(prefix);
        }
        out.extend_from_slice(part);
    }
"###

def source :=
  r###"// Generated from proofs/ThorHandoffRust.lean. Compare only. Never publish this vector.
use super::{admissible, capture, text};

pub(in super::super) fn directory_expected(raw: &[u8], library: bool, digest: &str) -> Option<Vec<u8>> {
    if raw.len() > 65536 {
        return None;
    }
    let file = capture(raw, library)?;
    if !admissible(&file, library) || text(&file, library, false) != raw {
        return None;
    }
    let mut name = format!("__thor_{}_", &digest[..12]);
    while raw.windows(name.len()).any(|w| w == name.as_bytes()) {
        name.push_str("x_");
    }
    let prefix = name.as_bytes();
    let qualified = file.param == b"type_of" || file.symbol == b"type_of"
        || file.steps.iter().any(|step| step.id == b"type_of");
    let odin = true;
    let mut out = Vec::new();
"### ++ statements "    " header ++ String.join (before.map emit) ++
  r###"    let mut prev = file.param;
    for step in &file.steps {
"### ++ statements "        " statement ++
  r###"        prev = step.id;
    }
"### ++ statements "    " exit ++ String.join (after.map emit) ++
  r###"    Some(out)
}
"###

end ThorHandoffRust

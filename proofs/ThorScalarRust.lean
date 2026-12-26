import ThorScalarNative

/- Fixed Rust vocabulary, with two interpretations for the output program.
   The kernel checks the actual module including the cursor and guard idioms.
   Standard Rust slice, byte, set and vector operations have their usual
   semantics. No trust in a translation result supplied by the compiler. -/
namespace ThorScalarRust
open ThorScalar ThorScalarNative

inductive Piece where
  | bytes (s : String)
  | pkg | symbol | param | id | literal | infixOp | prev
  | mode (object app : String)
  | dialect (target source : String)

open Piece

def header : List Piece :=
  [bytes "package ", pkg, mode "\n@(export)\n" "\n", symbol, dialect " :: proc(" " :: fn(",
   param,bytes ": int) -> int {\n"]

def statement : List Piece :=
  [bytes "    ", id, dialect " := " " :> ", literal, infixOp, prev, bytes "\n"]

def exit : List Piece :=
  [dialect "    return " "    ", prev, mode "\n}\n" "\n}\nmain :: proc() {}\n"]

def value (f : File) (d : Syntax) (lib : Bool) (a : Step) (x : Bytes) : Piece → Bytes
  | .bytes s => ascii s
  | .pkg => f.pkg
  | .symbol => f.symbol
  | .param => f.param
  | .id => a.localName
  | .literal => a.literal
  | .infixOp => [32,a.op,32]
  | .prev => x
  | .mode obj app => ascii (if lib then obj else app)
  | .dialect dst src => ascii (if d = .odin then dst else src)

def empty : Step := ⟨[],[],0⟩

def loop (f : File) (d : Syntax) (lib : Bool) (out x : Bytes) : List Step → Bytes
  | [] => out ++ exit.flatMap (value f d lib empty x)
  | a::rest => loop f d lib (out ++ statement.flatMap (value f d lib a x)) a.localName rest

def printFile (f : File) (lib : Bool) (d : Syntax) :=
  loop f d lib (header.flatMap (value f d lib empty [])) f.param f.steps

theorem machine_loop f d lib out x steps :
    loop f d lib out x steps = write d lib out x steps := by
  induction steps generalizing out x with
  | nil =>
    cases d <;> simp [loop,write,exit,value,exitText,suffixText,List.append_assoc]
  | cons a tail ih =>
    rw [loop,ih,write]
    cases d <;> simp [statement,value,assignText,List.append_assoc,show ascii "\n" = [10] from rfl]

theorem printed f lib d : printFile f lib d = text d lib f := by
  unfold printFile
  rw [machine_loop,← ThorScalarNative.bytes,emit]
  cases d <;> simp [header,value,afterPackage,introText,List.append_assoc]

def execute (lib : Bool) (s : Bytes) : Option Bytes := do
  let f ← file lib s
  if !guardFile lib f || printFile f lib .thor != s then none else some (printFile f lib .odin)

theorem compiled (lib s) : execute lib s = translate lib s := by
  unfold execute translate
  cases h : file lib s with
  | none => rfl
  | some f => simp [checked h,printed,ThorScalarNative.bytes]

def quoted (s : String) := "b\"" ++ String.ofList (s.toList.flatMap fun c => if c == '\n' then ['\\','n'] else [c]) ++ "\""
def rhs : Piece → String
  | .bytes s => quoted s
  | .pkg => "file.pkg"
  | .symbol => "file.symbol"
  | .param => "file.param"
  | .id => "step.id"
  | .literal => "step.value"
  | .infixOp => "&[32, step.op, 32]"
  | .prev => "prev"
  | .mode obj app => "if library { " ++ quoted obj ++ " } else { " ++ quoted app ++ " }"
  | .dialect dst src => "if odin { " ++ quoted dst ++ " } else { " ++ quoted src ++ " }"

def statements (indent : String) (xs : List Piece) :=
  String.join (xs.map fun piece => indent ++ "out.extend_from_slice(" ++ rhs piece ++ ");\n")

-- These are closed primitives, not holes matched against arbitrary Rust.
-- Keep the control structure, fallbacks and short reads under review too.
def keywords : List Nat → List String → String
  | [], _ => ""
  | n::ns, words => "        " ++ String.intercalate ", " ((words.take n).map quoted) ++
    ",\n" ++ keywords ns (words.drop n)

def moduleText :=
  r###"// Closed integer files. The byte grammar and program are checked against
// ThorScalar and ThorScalarNative during the Lean audit. Fall back on every
// noncanonical spelling, unknown binding, unsupported flag or extra byte.
use std::collections::BTreeSet;

fn word<'a>(input: &mut &'a [u8]) -> &'a [u8] {
    let size = input.iter().take_while(|b| b.is_ascii_alphanumeric() || **b == b'_').count();
    let (word, tail) = input.split_at(size);
    *input = tail;
    word
}

fn name(word: &[u8]) -> bool {
    const RESERVED: &[&[u8]] = &[
"### ++ keywords [8,8,7,7,6,8,8] reserved ++ r###"    ];
    word.first().is_some_and(u8::is_ascii_alphabetic) && !RESERVED.contains(&word)
}

fn number(n: &[u8]) -> bool {
    !n.is_empty() && n.len() <= 9 && n.iter().all(u8::is_ascii_digit)
        && (n.len() == 1 || n[0] != b'0')
}

struct Step<'a> {
    id: &'a [u8],
    value: &'a [u8],
    op: u8,
}

struct File<'a> {
    pkg: &'a [u8],
    symbol: &'a [u8],
    param: &'a [u8],
    steps: Vec<Step<'a>>,
}

fn capture(raw: &[u8], library: bool) -> Option<File<'_>> {
    let mut input = raw.get(8..)?;
    let pkg = word(&mut input);
    input = input.get(if library { 11.. } else { 1.. })?;
    let symbol = word(&mut input);
    input = input.get(7..)?;
    let param = word(&mut input);
    input = input.get(16..)?;
    let mut steps = Vec::new();
    loop {
        input = input.get(4..)?;
        let id = word(&mut input);
        if input.first() == Some(&10) || id == b"return" {
            break;
        }
        input = input.get(4..)?;
        let value = word(&mut input);
        let op = *input.get(1)?;
        input = input.get(3..)?;
        word(&mut input);
        input = input.get(1..)?;
        steps.push(Step { id, value, op });
    }
    Some(File { pkg, symbol, param, steps })
}

fn admissible(file: &File<'_>, library: bool) -> bool {
    let package = if library { name(file.pkg) } else { file.pkg == b"main" };
    if !package || !name(file.symbol) || !name(file.param)
        || file.symbol == file.param || file.steps.is_empty()
    {
        return false;
    }
    let mut used = BTreeSet::from([file.param, file.symbol]);
    for step in &file.steps {
        if !name(step.id) || !number(step.value) || !matches!(step.op, b'*' | b'+' | b'-') {
            return false;
        }
        if !used.insert(step.id) {
            return false;
        }
    }
    true
}

fn text(file: &File<'_>, library: bool, odin: bool) -> Vec<u8> {
    let mut out = Vec::new();
"### ++ statements "    " header ++
  r###"    let mut prev = file.param;
    for step in &file.steps {
"### ++ statements "        " statement ++
  r###"        prev = step.id;
    }
"### ++ statements "    " exit ++
  r###"    out
}

pub(super) fn translate(raw: &[u8], library: bool) -> Option<Vec<u8>> {
    let file = capture(raw, library)?;
    if !admissible(&file, library) || text(&file, library, false) != raw {
        return None;
    }
    Some(text(&file, library, true))
}

#[path = "scalar_handoff.rs"]
pub(super) mod handoff;
"###

def shipped := include_str "../rust/src/scalar.rs"

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem installed : shipped.toList = moduleText.toList := by
  simp only [moduleText, String.toList_append]
  decide +kernel

end ThorScalarRust

import P3Child
import P3Literal

/- Compiler output contains arbitrary bytes. A malformed UTF-8 unit can
   be replaced in progress text. It must fail a JSON string instead of
   turning bad bytes into a legitimate file or diagnostic. -/
namespace Production.Delivery.Child.Output
open ThorInput (Bytes)
set_option autoImplicit false

abbrev Tape := List Nat
def malformed := 0x110000

def trail (n : Nat) := 0x80 ≤ n && n ≤ 0xbf

def validSecond (a b : Nat) :=
  trail b && (a != 0xe0 || b ≥ 0xa0) && (a != 0xed || b < 0xa0) &&
    (a != 0xf0 || b ≥ 0x90) && (a != 0xf4 || b < 0x90)

-- Restart at the first byte that cannot complete this scalar. A
-- truncated but otherwise valid prefix is one replacement character.
def consume : Nat → Bytes → Tape
  | 0,_ | _,[] => []
  | n+1,a::tail =>
    if a < 128 then a :: consume n tail
    else if a < 0xc2 || a > 0xf4 then malformed :: consume n tail
    else match tail with
    | [] => [malformed]
    | b::rest =>
      if !validSecond a b then malformed :: consume n tail
      else if a < 0xe0 then ((a-0xc0)*64 + (b-128)) :: consume n rest
      else match rest with
      | [] => [malformed]
      | c::more =>
        if !trail c then malformed :: consume n rest
        else if a < 0xf0 then ((a-0xe0)*4096 + (b-128)*64 + (c-128)) :: consume n more
        else match more with
        | [] => [malformed]
        | d::finish =>
          if !trail d then malformed :: consume n more
          else ((a-0xf0)*262144 + (b-128)*4096 + (c-128)*64 + (d-128)) :: consume n finish

def codes (raw : Bytes) := consume raw.length raw

def lossy (raw : Tape) :=
  String.ofList (raw.map fun n => Char.ofNat (if n == malformed then 0xfffd else n))

def trimmed (s : String) :=
  String.ofList (((s.toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse)

def ws (n : Nat) := n == 32 || n == 9 || n == 13 || n == 10
def skip (raw : Tape) := raw.dropWhile ws

def unit (a b c d : Nat) : Option Nat := do
  guard (a < 128 && b < 128 && c < 128 && d < 128)
  Literal.unit (Char.ofNat a) (Char.ofNat b) (Char.ofNat c) (Char.ofNat d)

def quoted : Tape → Option (List Char × Tape)
  | [] => none
  | 34::rest => some ([],rest)
  | 92::117::a::b::c::d::tail => do
    let u ← unit a b c d
    if 0xd800 ≤ u && u ≤ 0xdbff then
      let 92::117::w::x::y::z::more := tail | none
      let v ← unit w x y z
      guard (0xdc00 ≤ v && v ≤ 0xdfff)
      let (cs,after) ← quoted more
      return (Char.ofNat (0x10000 + 1024*(u-0xd800) + (v-0xdc00))::cs,after)
    guard (u < 0xd800 || 0xdfff < u)
    let (cs,after) ← quoted tail
    return (Char.ofNat u::cs,after)
  | 92::c::tail => do
    guard (c < 128)
    let ch ← Literal.escape (Char.ofNat c)
    let (cs,after) ← quoted tail
    return (ch::cs,after)
  | c::tail => do
    guard (c ≥ 32 && c != 92 && c < malformed)
    let (cs,after) ← quoted tail
    return (Char.ofNat c::cs,after)
termination_by structural raw => raw

def string : Tape → Option (String × Tape)
  | 34::rest => (quoted rest).map (fun (cs,left) => (String.ofList cs,left))
  | _ => none

theorem ascii (n : Nat) (ns : Bytes) (small : n < 128) :
    codes (n::ns) = n :: codes ns := by simp [codes,consume,small]

theorem badString (ns : Tape) : quoted (malformed::ns) = none := by
  simp [malformed,quoted,guard]

end Production.Delivery.Child.Output

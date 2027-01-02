import ThorC15Read
import ThorFrontLex

/- Handwritten tokenizer. Decode the digit switch and the four numeric
   escape instructions from the real file. The interpreter models the
   offset at the first byte after the backslash. For a successful escape
   every rune consumed is ASCII. On failure stop at the first bad rune. -/
namespace ThorC15Escape
open ThorC15Read ThorInput
set_option maxHeartbeats 24000000
set_option maxRecDepth 75000
set_option synthInstance.maxSize 3200

abbrev Digit := Nat × Nat × Nat
abbrev Op := Nat × Nat × Nat
abbrev Code := List Digit × Op × Op × Op × Op
def source : String := include_str "../frontend/tokenizer/tokenizer.odin"

def digitCase (label action : String) : Option Digit := do
  let [lo,'\'','.','.','=','\'',hi] := (← strip "\tcase '" "':" label).toList | none
  let a ← strip "\t\treturn int(r-'" ")" action
  let sub::'\''::rest := a.toList | none
  guard (sub == lo)
  let add ← match rest with
    | [] => some 0
    | [' ','+',' ','1','0'] => some 10
    | _ => none
  return (lo.toNat,hi.toNat,add)

def assignment (s : String) : Option Op := do
  let text ← strip "\t\tn, base, max = " "" s
  let [a,b,c] := separate ',' text.toList [] | none
  let n ← match a with
    | "2" => some 2 | "3" => some 3 | "4" => some 4 | "8" => some 8 | _ => none
  let radix ← match b with | " 8" => some 8 | " 16" => some 16 | _ => none
  let limit ← match c with | " 255" => some 255 | " utf8.MAX_RUNE" => some 0x10ffff | _ => none
  return (n,radix,limit)

-- Only the straight-line digit loop below is supported. In particular,
-- advancing before reporting a bad digit is a different program.
def decode (body : List String) : Option Code := do
  let ["digit_val :: proc(r: rune) -> int {","\tswitch r {",l1,d1,l2,d2,l3,d3,"\t}","\treturn 16","}",""] := body.take 12 | none
  let ["scan_escape :: proc(t: ^Tokenizer, scalar_only := false) -> bool {","\toffset := t.offset","",
    "\tn: int","\tbase, max: u32","\tswitch t.ch {",
    "\tcase 'a', 'b', 'e', 'f', 'n', 't', 'v', 'r', '\\\\', '\\'', '\\\"':",
    "\t\tadvance_rune(t)",
    "\t\treturn true",
    "",
    "\tcase '0'..='7':",
    oct,
    "\tcase 'x':",
    "\t\tadvance_rune(t)",
    x,
    "\tcase 'u':",
    "\t\tadvance_rune(t)",
    u,
    "\tcase 'U':",
    "\t\tadvance_rune(t)",
    big] := (body.drop 12).take 21 | none
  guard (body.drop 33 == ["\tcase:",
    "\t\tif t.ch < 0 {",
    "\t\t\terror(t, offset, \"escape sequence was not terminated\")",
    "\t\t} else {",
    "\t\t\terror(t, offset, \"unknown escape sequence\")",
    "\t\t}",
    "\t\treturn false",
    "\t}",
    "",
    "\tx: u32",
    "\tfor n > 0 {",
    "\t\td := u32(digit_val(t.ch))",
    "\t\tfor d >= base {",
    "\t\t\tif t.ch < 0 {",
    "\t\t\t\terror(t, t.offset, \"escape sequence was not terminated\")",
    "\t\t\t} else {",
    "\t\t\t\terror(t, t.offset, \"illegal character %d in escape sequence\", t.ch)",
    "\t\t\t}",
    "\t\t\treturn false",
    "\t\t}",
    "",
    "\t\tx = x*base + d",
    "\t\tadvance_rune(t)",
    "\t\tn -= 1",
    "\t}",
    "",
    "\tif x > max || (scalar_only && 0xd800 <= x && x <= 0xdfff) {",
    "\t\terror(t, offset, \"escape sequence is an invalid Unicode code point\")",
    "\t\treturn false",
    "\t}",
    "\treturn true",
    "}"])
  return ([← digitCase l1 d1,← digitCase l2 d2,← digitCase l3 d3],
    ← assignment oct,← assignment x,← assignment u,← assignment big)

def fragment (src : String) :=
  ((lines src).dropWhile (· != "digit_val :: proc(r: rune) -> int {")).takeWhile
    (· != "scan_rune :: proc(t: ^Tokenizer, scalar_only := false) -> string {")

def read (src : String) : Option Code := do
  let ""::rev := (fragment src).reverse | none
  decode rev.reverse

def installed : Code :=
  ([(48,57,0),(65,70,10),(97,102,10)],(3,8,255),(2,16,255),(4,16,0x10ffff),(8,16,0x10ffff))

theorem decoded : read source = some installed := by decide +kernel

def value (table : List Digit) (r : Nat) :=
  (table.findSome? fun (lo,hi,base) =>
    if lo ≤ r && r ≤ hi then some (r - lo + base) else none).getD 16

theorem hexDigit (c : Nat) : value installed.1 c = ThorFrontLex.hex c := by
  simp [value,installed,ThorFrontLex.hex,digit,List.findSome?_cons]
  by_cases low : 48 ≤ c ∧ c ≤ 57
  · simp [low]
  by_cases mid : 65 ≤ c ∧ c ≤ 70
  · simp [low,mid]; omega
  by_cases high : 97 ≤ c ∧ c ≤ 102
  · simp [low,mid,high]; omega
  simp [low,mid,high]

end ThorC15Escape

import P3RichProofs
import P3Stops
import P3OwnerTests

namespace Production.Standard.Packages.Formatting
open PartC Flow
open Calibration (visit trial)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 75000
set_option maxHeartbeats 120000000

def raw := include_str "fixtures/rich/main.thor"
def program (body : String) :=
  "package main\nimport \"core:fmt\"\nmain :: proc() {\n    " ++ body ++ "\n}\n"

def lines (xs : List String) : List Effect :=
  xs.map fun s => .io "stdout" (spelling s ++ [10])

def output := lines ["{12,345}","7","4","2","0007/2"," +12,345|0x003039|00,012,345",
  "true|bool|int","界n=12345界界|n=1","7","0b11000000111001","\\12345","8"]

theorem worked : trial raw 250 1000 = some output := by decide +kernel

def helpers := include_str "fixtures/format_calls/main.thor"
def helperOutput := lines ["n=42","4","n=123","5","4","\"n=42\"|n=|6e3d3432",
  "\"A界é🔥\"|41E7958C"]

theorem forwarded : trial helpers 250 1000 = some helperOutput := by decide +kernel

-- Escaped ASCII includes DEL. Unicode marks, separators and unassigned
-- code points stay escaped unless the SDK classifies them as printable.
theorem quoting :
    Interpolation.quoteChar (Char.ofNat 0x7f) = some "\\x7f".toList ∧
    Interpolation.quoteChar (Char.ofNat 0xa0) = some "\\u00a0".toList ∧
    Interpolation.quoteChar (Char.ofNat 0x301) = some "\\u0301".toList ∧
    Interpolation.quoteChar (Char.ofNat 0x10ffff) = some "\\U0010ffff".toList ∧
    Interpolation.quoteChar 'β' = some ['β'] ∧
    Interpolation.quoteChar '🔥' = some ['🔥'] := by decide +kernel

theorem direct : trial (program "n := 42; fmt.println(f\"{n}\")") 40 60 = some (lines ["42"]) :=
  by decide +kernel

def diagnostic (s : String) := (visit s).map fun g => g.code.flatMap fun f => f.2.errors
def issue (key : String) (lo hi : Nat) : Cause :=
  ⟨"check",key,("/p/main.thor",lo,hi),[]⟩

def bad (f : String) := program ("fmt.println(f\"界" ++ f ++ "\")")
def named := "package main\nlabel :: fn(n: int) -> string {\n    x := f\"{n}\"\n    return f\"{n}\"\n}\nmain :: proc() {}\n"

theorem outstanding : diagnostic named = some [issue "fn-named" 49 50] := by decide +kernel
theorem flag : diagnostic (bad "{42:00d}") = some [issue "format-fields" 73 76] := by decide +kernel
theorem wrongWidth : diagnostic (bad "{42:{false}d}") = some [issue "format-fields" 74 79] :=
  by decide +kernel
theorem grouping : diagnostic (bad "{42:,x}") = some [issue "format-fields" 70 72] :=
  by decide +kernel

def cases := [("{42:5.}",73,75),("{42:^-7d}",73,77),("{42:'_'07d}",73,79),
  ("{42:9223372036854775408d}",73,93),("{true:d}",70,74),("{true:.1t}",70,74),("{42:s}",70,72)]
example : cases.all (fun (f,i,j) =>
    diagnostic (bad f) == some [issue "format-fields" i j]) = true := by decide +kernel

def declaration (s : String) := "package main\n" ++ s ++ "\nmain :: proc() {}\n"
def param := declaration "f :: fn(n: string) -> string { return n }"
def literal := declaration "f :: fn(n: int) -> string { return \"test\" }"
def factory := declaration "f :: fn(n: int) -> string { return f\"{n}\" }\ng :: fn(n: int) -> int { x := f(n); return 2 }"

def borrowed (i j start last : Nat) : Cause :=
  ⟨"check","fn-result",("/p/main.thor",i,j),[("/p/main.thor",start,last)]⟩

theorem parameter : diagnostic param = some [borrowed 35 41 21 22] := by decide +kernel
theorem constant : diagnostic literal = some [borrowed 32 38 48 54] := by decide +kernel
theorem unclaimed : diagnostic factory = some [issue "fn-named" 82 83] := by decide +kernel

def negative := program "w := -1; fmt.println(f\"{42:{w}d}\")"
theorem stop : Stops.trap negative 40 80 "width" = some ([],("/p/main.thor",80,81),0) :=
  by decide +kernel

def stale := program "x := f\"{42}\"; y := x; delete(x); fmt.println(y)"
def trace : List Site := [(39,101),(57,64),(52,53),(66,67),(74,83),(85,99)].map
  (fun (i,j) => ("/p/main.thor",i,j))
theorem observed : Owned.path stale 50 90 = some trace := by decide +kernel

example : trial (program "x := f\"{1}\"; fmt.println(x)") 50 90 = none := by decide +kernel
example : trial (program "fmt.println(f!\"{1}\")") 50 90 = none := by decide +kernel
example : trial (program "fmt.println(f\"{f\"{42}\"}\")") 50 90 = some (lines ["42"]) :=
  by decide +kernel
example : trial (program "fmt.println(f\"界\\n{{{1}}}\")") 50 90 =
    some (lines ["界\n{1}"]) := by decide +kernel

end Production.Standard.Packages.Formatting

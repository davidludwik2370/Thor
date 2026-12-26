import P3CallTests

namespace Production.Standard.Calls.Tests
open PartC Flow
open RequestTests (host)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def entryText := "package main\nimport \"core:fmt\"\nmain :: proc() { fmt.println(delta(7, 2)) }\n"
def helper (rhs : String) := "package main\ndelta :: fn(a: int, b: int) -> int { " ++ rhs ++ " }\n"
def pair (other : String) : Origins.Prepared :=
  let i := input entryText
  {i with entries := ⟨"/p","helper.thor",spelling other⟩::i.entries}

def output (src : Origins.Prepared) : Option Answer := do
  let fs ← recognize host src
  guard ((fs.flatMap (fun f => f.2.errors)).isEmpty)
  let done ← Stage.replay 160 (Stage.schedule fs)
  let m := machine done.code
  let q ← Flow.enter m (initial [] [])
  finish 90 q

def prints (n : BitVec 64) : Option Answer :=
  some ⟨[Blocks.newline n],.returned [],Literal.initial⟩

example : output (pair (helper "a - b * 2")) = prints 3 := by decide +kernel
example : output (pair (helper "(a - b) * 2")) = prints 10 := by decide +kernel
example : output (pair (helper "b - a * 2")) = prints (-12) := by decide +kernel
example : output (pair (helper "a - b - b")) = prints 3 := by decide +kernel
example : output (pair (helper "a - (b - b)")) = prints 7 := by decide +kernel
example : output (pair (helper "a - b * 2")) ≠ prints 10 := by decide +kernel

-- Half-open offsets in the helper, not in its caller. A syntactically
-- valid but dead branch still has a mandatory check.
def frozen := "package main\ndelta :: proc(a: int, b: int) -> int {\n" ++
  "    z :> a - b\n    if false { z = 0 }\n    return z\n}\n"

def violationSite : Cause :=
  ⟨"check","binding-immutable",("/p/helper.thor",82,83),[("/p/helper.thor",56,57)]⟩

theorem inactive : (recognize host (pair frozen)).map (fun fs =>
    fs.flatMap (fun f => f.2.errors)) = some [violationSite] := by decide +kernel

-- Unrecognized source belongs to later clauses. No caller or parser
-- failure can be repurposed as a successful parse or semantic refusal.
def missing (s : String) := (recognize host (pair s)).isNone
example : (recognize host (input entryText)).isNone := by decide +kernel
example : missing (helper "a + unknown") := by decide +kernel
example : missing (helper "a + b]") := by decide +kernel
example : missing (helper "a == b") := by decide +kernel
example : missing (helper "delta(a)") := by decide +kernel
example : missing (helper "delta(a, false)") := by decide +kernel
example : missing (helper "delta(a,b) = a") := by decide +kernel
example : missing (helper "a - b" ++ "delta :: proc() {}\n") := by decide +kernel
example : missing (helper "g(a)" ++ "g :: proc(n: int) -> int { return n }\n") := by decide +kernel
example : missing "package main\ndelta :: proc(a: int, b: int) -> int { if a > b { return b } }\n" :=
  by decide +kernel

-- The same function definition is callable from a package interface.
-- Refuse malformed actuals even when the values could be truncated.
def invoke (key : String) (args : List Value) : Option Answer := do
  let m := machine valid
  finish 90 (← Flow.enter m (.invoke key args Literal.initial))
example : invoke "combine" [Pilot.encode 2,Pilot.encode 7] =
    some ⟨[],.returned [Pilot.encode 27],Literal.initial⟩ := by decide +kernel
example : invoke "combine" [Pilot.encode 2] = none := by decide +kernel
example : invoke "combine" [Pilot.encode 2,⟨"int",[7],[]⟩] = none := by decide +kernel
example : invoke "combine" [Pilot.encode 2,⟨"bool",[1],[]⟩] = none := by decide +kernel
example : invoke "missing" [] = none := by decide +kernel

end Production.Standard.Calls.Tests

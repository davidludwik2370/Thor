import P3GeneralSourceObligations
import P3GeneralSourceProtocolCases

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold Check
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def summary (source : Option Universe) := do
  let s ← source
  let a := Question.answers (← Question.solve s)
  let ms ← entries s a cmd
  return (ms.length,(refs ms).length,Check.closed ms,noAlloc a ms,(promises ms).length)

def checkedCalls (source : Option Universe) : Preflight :=
  match source with
  | none => .incomplete
  | some s =>
    match Question.solve s with
    | none => .incomplete
    | some ds => callPolicy s (Question.answers ds) cmd

def reports (project : Option Universe) : Option (List Cause) :=
  match checkedCalls project with
  | .invalid c cs => some (c::cs)
  | .ready => some []
  | .incomplete => none

def marked (action : String) :=
  exampleOf ("@(unused) work :: proc() {}\nmain :: proc() { " ++ action ++ " }")

#guard reports (marked "") == some []
#guard reports (marked "work()") == some [⟨"check","attr-unused",("/p/s.thor",58,62),[("/p/s.thor",23,27)]⟩]
#guard reports (marked "when false { work() }") == some []
#guard (reports (marked "if false { work() }")).any (·.length == 1)
#guard (reports (marked "defer work()")).any (·.length == 1)
#guard (reports (marked "if x := 1; true { work() }")).any (·.length == 1)
#guard (reports (marked "when true { work() }")).any (·.length == 1)
#guard (reports (marked "missing()")).isNone
#guard (reports (exampleOf "@(unused) x :: proc() -> int { return 1 }
other :: proc(a:int) {}
main :: proc() { a := x(); other(a) }")).any (·.length == 1)
#guard (reports (exampleOf "@(unused) x :: proc() -> int { return 1 }
other :: proc(a:int) {}
main :: proc() { other(x()) }")).any (·.length == 1)

-- The unused body does not affect the executable graph. Its declaration
-- and call obligations still have to be checked.
def unusedBody := exampleOf "@(unused) f :: proc() {}
other :: proc() { f() }
main :: proc() {}"
#guard linkSize unusedBody == some (1,0)
#guard (reports unusedBody).any (·.length == 1)
#guard summary unusedBody == some (3,1,true,true,0)
#guard (summary (exampleOf "f :: proc() -> int { return false }
main :: proc() {}")).isNone
#guard (summary (exampleOf "when false { f :: proc() -> int { return false } }
main :: proc() {}")) == some (1,0,true,true,0)

def qualify := indexOf
  [⟨"/p","m.thor",ThorFrontResolve.spelling "package main
import c \"calc\"
work :: proc() {}
main :: proc() { work(); c.work() }"⟩,
   ⟨"/p/calc","f.thor",ThorFrontResolve.spelling "package calc
@(unused) work :: proc() {}"⟩]
#guard reports qualify == some [⟨"check","attr-unused",("/p/m.thor",74,78),[("/p/calc/f.thor",23,27)]⟩]
#guard summary qualify == some (3,2,true,true,0)

#guard summary cycle == some (3,4,true,true,0)
#guard summary (composite "a") == some (4,3,true,true,0)
#guard summary (exampleOf "@(no_alloc) one :: proc() { two() }
two :: proc() { one() }
main :: proc() {}") == some (3,2,true,true,1)
#guard summary (exampleOf "even :: proc(i:int) -> bool { if i == 0 { return true }; return odd(i-1) }
odd :: proc(i:int) -> bool { if i == 0 { return false }; return even(i-1) }
test :: fn(i:int) -> bool { even(i) }
main :: proc() {}") == some (4,3,true,true,0)
#guard summary (exampleOf "Alias :: int
N :: 1
f :: proc() -> Alias { return N }
main :: proc() {}") == some (4,0,true,true,0)
#guard (summary (exampleOf "f :: proc() { g() }
main :: proc() {}")).isNone
#guard (summary (exampleOf "@(unknown_tag) f :: proc() {}
main :: proc() {}")).isNone
#guard (reports (exampleOf "@(unused, unused) f :: proc() {}
main :: proc() {}")).any (·.length == 1)

end Production.Standard.General.Source.Raw.Tests

import P3GeneralSourceReview
import P3GeneralSourceCheckCases

namespace Production.Standard.General.Source.Raw.Tests
open Packages.Tests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

-- Test observations distinguish an absent continuation input from a
-- genuine source error. The continuation does no further checking here.
inductive Step where
  | missing | next | issue (c : Cause)
  deriving DecidableEq

def inspect (project : Option Universe) (action : ThorShipPlan.Action := .build)
    (flags : List String := []) : Step :=
  let i := {input with command := {cmd with action,flags}}
  match Check.proceed i project (fun x =>
      .ask (.binding (if x.isSome then "next" else "missing")) fun _ =>
        .reject ⟨"test","continuation should not be forced",("",0,0),[]⟩ []) with
  | .reject c _ => .issue c
  | .ask (.binding "next") _ => .next
  | _ => .missing

#guard inspect cycle == .next
#guard inspect (composite "a") == .next
#guard inspect (composite "a") .vet == .next
#guard inspect (composite "true") ==
  .issue ⟨"check","program-odin",("/p/leaf/base.thor",52,56),[]⟩
#guard inspect (composite "true") .vet == inspect (composite "true")
#guard inspect (composite "not_found") == .missing
#guard inspect none == .missing
#guard inspect (exampleOf "p :: proc() {}") == .missing
#guard inspect (exampleOf "p :: proc() { unknown() }\nmain :: proc() {}") == .missing
#guard inspect (backEdge "import again \"..\"") == .missing
#guard inspect (marked "work()") ==
  .issue ⟨"check","attr-unused",("/p/s.thor",58,62),[("/p/s.thor",23,27)]⟩
#guard inspect (marked "work()") .run == inspect (marked "work()")
#guard inspect (marked "work()") .vet == inspect (marked "work()")
#guard inspect (marked "when false { work() }") == .next
#guard inspect (marked "if false { work() }") ==
  .issue ⟨"check","attr-unused",("/p/s.thor",69,73),[("/p/s.thor",23,27)]⟩
#guard inspect qualify ==
  .issue ⟨"check","attr-unused",("/p/m.thor",74,78),[("/p/calc/f.thor",23,27)]⟩
#guard inspect (exampleOf "@(no_alloc, private=\"file\")\n@(unused) work :: proc() {}
main :: proc() {}") == .next
#guard inspect (exampleOf "@(vet_ignore={.unused}) work :: proc() {}
main :: proc() { work() }") == .next
#guard inspect (exampleOf "@(vet_ignore={.unused},unused) work :: proc() {}
main :: proc() { work() }") ==
  .issue ⟨"check","attr-unused",("/p/s.thor",79,83),[("/p/s.thor",44,48)]⟩

-- Standalone checks are independent of calls and of runtime assert policy.
def withTest (sourceText : String) := exampleOf (sourceText ++ "\nmain :: proc() {}")
def failure := Step.issue ⟨"check","program-odin",("/p/s.thor",13,20),[]⟩
#guard inspect (withTest "#assert(false)") == failure
#guard inspect (withTest "#assert(false)") .build ["-disable-assert"] == failure
#guard inspect (withTest "#assert(false)") .run ["-disable-assert","-no-bounds-check","-o:speed"] == failure
#guard inspect (withTest "#assert(false)") .vet == failure
#guard inspect (withTest "#assert(false, \"wrong\")") == failure
#guard inspect (withTest "#assert(true, \"ok\")") == .next
#guard inspect (withTest "#assert(true, 4)") == .missing
#guard inspect (withTest "#assert(1)") == .missing
#guard inspect (withTest "#assert(missing)") == .missing
#guard inspect (withTest "#assert(N == 4)\nN :: 2*2") == .next
#guard inspect (withTest "#assert(N == 3)\nN :: 2*2") == failure
#guard inspect (withTest "when false { #assert(false) }") == .next
#guard inspect (withTest "when false { #assert(missing) }") == .next
#guard inspect (withTest "when true { #assert(false) }") ==
  .issue ⟨"check","program-odin",("/p/s.thor",25,32),[]⟩
#guard inspect (withTest "when false { #assert(false) } else { #assert(1 == 1) }") == .next
#guard inspect (withTest "when undecided { #assert(false) }") == .missing
#guard inspect (withTest "#assert(true)\n#assert(false)") ==
  .issue ⟨"check","program-odin",("/p/s.thor",27,34),[]⟩

def atMain (body : String) := exampleOf ("main :: proc() { " ++ body ++ " }")

#guard inspect (atMain "#assert(false)") ==
  .issue ⟨"check","program-odin",("/p/s.thor",30,37),[]⟩
#guard inspect (atMain "N :: 3; #assert(N == 3)") == .next
#guard inspect (atMain "#assert(N == 3); N :: 3") == .next
#guard inspect (atMain "N := 3; #assert(N == 3)") == .missing
#guard inspect (atMain "N :: 3; { N :: 2; #assert(N == 2) }; #assert(N == 3)") == .next
#guard inspect (atMain "N :: 3; { N := 2; #assert(N == 3) }") == .missing
#guard inspect (atMain "when false { #assert(false) }") == .next
#guard inspect (atMain "if false { #assert(false) }") ==
  .issue ⟨"check","program-odin",("/p/s.thor",41,48),[]⟩
#guard inspect (atMain "a := 1; defer { #assert(false) }") ==
  .issue ⟨"check","program-odin",("/p/s.thor",46,53),[]⟩
#guard (linkSize (atMain "x := 0; #assert(false)")).isNone
#guard (linkSize (atMain "if false { #assert(false) }")).isNone
#guard linkSize (atMain "when false { #assert(false) }") == some (1,0)

end Production.Standard.General.Source.Raw.Tests

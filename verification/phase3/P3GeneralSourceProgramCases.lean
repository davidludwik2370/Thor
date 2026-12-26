import P3GeneralSourceProgram
import P3GeneralSourceCursorCases

namespace Production.Standard.General.Source.Raw.Tests
open Sequence.Fold
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def mainOf (text : String) (a : Catalog.Answers := noAnswer) :=
  (exampleOf text).bind (fun s => executable s a "/p")

#guard mainOf "main :: proc() {}" == some (("/p/s.thor",13,17),[])
#guard (index.bind (fun s => executable s noAnswer "/p")).isSome
#guard (index.bind (fun s => executable s noAnswer "/p/calc")).isNone
#guard (mainOf "main :: proc(unused:int) {}").isNone
#guard (mainOf "main :: proc() -> int { return 0 }").isNone
#guard (mainOf "main :: fn() {}").isNone
#guard (mainOf "main :: proc \"c\" () {}").isNone
#guard (mainOf "main := proc() {}").isNone
#guard (mainOf "main :: 7").isNone
#guard (mainOf "f :: proc() {}\nmain :: f").isNone

def alternatives := "when true { main :: proc() {} } else { main :: proc() {} }"
#guard (mainOf alternatives).isNone
#guard mainOf alternatives (fun _ => some true) == some (("/p/s.thor",25,29),[])
#guard mainOf alternatives (fun _ => some false) == some (("/p/s.thor",52,56),[])
#guard ((variants [("a.thor","package main\nmain :: proc() {}\n"),
    ("b.thor","package main\nmain :: proc() {}\n")]).bind
    (fun s => executable s noAnswer "/p")).isNone

-- Key a multi-name declaration by its original slot before classifying
-- the initializer. An unknown key cannot select even a unique body.
def whichValue (name : String) : Option String := do
  let s ← exampleOf "first, second :: 2, 3"
  let key ← lookup (some s) "/p/s.thor" name
  let d ← declared s noAnswer key
  ThorFrontLex.decode (ThorIndexRoute.field d.unit.file.raw d.value.span)
#guard whichValue "first" == some "2"
#guard whichValue "second" == some "3"
#guard (whichValue "third").isNone

def whichKind (name : String) : Option Bool := do
  let s ← exampleOf "first :: #force_inline fn() -> int { 1 }\nsecond :: proc() {}"
  let key ← lookup (some s) "/p/s.thor" name
  let d ← declared s noAnswer key
  let (sig,_) ← d.routine
  pureKind d.unit sig
#guard whichKind "first" == some true
#guard whichKind "second" == some false
#guard (whichKind "third").isNone

end Production.Standard.General.Source.Raw.Tests

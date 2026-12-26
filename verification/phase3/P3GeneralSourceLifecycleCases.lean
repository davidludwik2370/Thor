import P3GeneralSourceLifecycle
import P3GeneralSourceDefaultCases

namespace Production.Standard.General.Source.Raw.Tests
open Startup Packages.Tests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

#guard route [("d","b"),("b","a")] ["c","b","a","d"] == some ["a","b","c","d"]
#guard route [("a","b"),("a","b")] ["a","b"] == some ["b","a"]
#guard route [("a","b"),("b","a")] ["b","a"] == none
#guard route [("a","b")] ["a"] == none
#guard route [("a","b")] ["b"] == none
#guard route [] ["b","b"] == none
#guard route [] [] == some []

def startupNames (src : Option Universe) (action : ThorShipPlan.Action := .build) := do
  let s ← src
  let (k,ms) ← Startup.prepare s {input with command := {cmd with action}}
  let a := Question.answers (← Question.solve s)
  (Startup.phases k ms).calls.mapM fun (c : PartC.Callee) => do
    return (← declared s a c.1).binder.entry.name

def hook (tag : String) (name : String) :=
  "@(" ++ tag ++ ") " ++ name ++ " :: proc \"contextless\"() {}\n"

def stages := exampleOf (hook "fini" "stop" ++ hook "init" "one" ++
    "main :: proc() {}\n" ++ hook "init, private=\"file\"" "two" ++ hook "fini" "three")
#guard startupNames stages == some ["one","two","main","three","stop"]
#guard startupNames stages .run == startupNames stages
#guard startupNames stages .vet == startupNames stages
#guard startupNames cycle == some ["main"]
#guard startupNames (exampleOf ("when false { " ++ hook "init" "skip" ++ "}\nmain :: proc() {}")) ==
    some ["main"]
#guard startupNames (variants [
    ("z.thor","package main\n" ++ hook "init" "z" ++ hook "fini" "zz"),
    ("a.thor","package main\nmain :: proc() {}\n" ++ hook "init" "a" ++ hook "fini" "aa")]) ==
    some ["a","z","main","zz","aa"]

def packageLifecycle := indexOf
  [⟨"/p","app.thor",ThorFrontResolve.spelling ("package main\nimport c \"calc\"\n" ++
    hook "init" "inMain" ++ "main :: proc() { c.work() }\n" ++ hook "fini" "outMain")⟩,
   ⟨"/p/calc","calc.thor",ThorFrontResolve.spelling ("package calc\nimport l \"../leaf\"\n" ++
    hook "fini" "outCalc" ++ hook "init" "inCalc" ++ "work :: proc() { l.work() }\n")⟩,
   ⟨"/p/leaf","leaf.thor",ThorFrontResolve.spelling ("package leaf\n" ++ hook "init" "inLeaf" ++
    "work :: proc() {}\n" ++ hook "fini" "outLeaf")⟩]
#guard startupNames packageLifecycle ==
  some ["inLeaf","inCalc","inMain","main","outMain","outCalc","outLeaf"]

def register (decl : String) := exampleOf (decl ++ "\nmain :: proc() {}")
def invalidHook (decl : String) : Bool :=
  match inspect (register decl) with
  | .issue c => c.rule == "program-odin"
  | _ => false

#guard invalidHook "@(init) a :: proc() {}"
#guard invalidHook "@(fini) a :: proc() {}"
#guard invalidHook "@(init) a :: proc \"contextless\"(x: int) {}"
#guard invalidHook "@(fini) a :: proc \"contextless\"() -> int { return 1 }"
#guard invalidHook (hook "init, fini" "a")
#guard invalidHook (hook "init, init" "a")
#guard inspect (register (hook "init" "a")) .build ["-disable-init-fini"] ==
    .issue ⟨"check","program-odin",("/p/s.thor",21,22),[]⟩
#guard inspect (register "@(init) a :: proc() {}") .build ["-feature:global-context"] == .missing
#guard inspect (register (hook "init=12" "a")) == .missing
#guard inspect (register "@(fini) a :: proc \"contextless\"() { absent() }") == .missing
#guard startupNames (variants [("a.thor","#+feature global-context\npackage main\n@(init) a :: proc() {}\nmain :: proc() {}\n")]) ==
    some ["a","main"]

end Production.Standard.General.Source.Raw.Tests

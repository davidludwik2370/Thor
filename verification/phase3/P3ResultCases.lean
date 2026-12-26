import P3ResultProofs
import P3Stops

namespace Production.Standard.Packages.Optional
open PartC Flow
open Calibration (diagnoses trial refusal)
set_option autoImplicit false
set_option maxRecDepth 75000
set_option maxHeartbeats 100000000

-- This also checks the final live owner set. There are two returns
-- through the same allocation, one while the store is still pending.
def raw := include_str "fixtures/optional/main.thor"
def out := ([1,3,3,13,14,27,5,15,15,7,15,4,17,4,5,11] : List (BitVec 64)).map Blocks.newline
theorem delivered : trial raw 240 1000 = some out := by decide +kernel

def sample (decls line : String) := "package main\n" ++ decls ++ "\nmain :: proc() { " ++ line ++ " }\n"
def pair := "pair :: proc() -> (int, int, bool) { return 3, 4, false }"
def site (p : Nat × Nat) : Site := ("/p/main.thor",p)
def cause (rule : String) (p : Nat × Nat) (others : List (Nat × Nat) := []) : Cause :=
  ⟨"check",rule,site p,others.map site⟩
def wrongBlank := sample pair "_,b := pair() or_else (7,8)"
def unexpected := cause "optional-list" (111,112)
theorem incorrect : diagnoses wrongBlank = some [unexpected] := by decide +kernel
example : diagnoses (sample pair "a,b := pair() or_else (_,8)") =
    some [unexpected] := by decide +kernel
example : diagnoses (sample pair "a,b := pair() or_else (1,2,3)") =
    some [cause "optional-list" (110,117)] := by decide +kernel
example : diagnoses (sample pair "a,b := pair() or_else (1,)") =
    some [cause "optional-list" (110,114)] := by decide +kernel
example : diagnoses (sample pair "a,b := pair() or_else (1,false)") =
    some [cause "optional-list" (113,118)] := by decide +kernel
example : diagnoses (sample pair "a,b :> pair() or_else (1,2); b = 3") =
    some [cause "binding-immutable" (117,118) [(90,91)]] := by decide +kernel
def wrongExit := sample pair "a,b := pair() or_return"
def unavailable := cause "optional-return" (95,111)
theorem noStatus : diagnoses wrongExit = some [unavailable] := by decide +kernel

def failedJob := sample (pair ++ "\nf :: proc() -> int { a,b := pair() or_panic; return a+b }") "x := #run f()"
def reached : Cause := ⟨"comptime","host-failure",site (151,159),[site (99,114)]⟩
theorem atUse : refusal failedJob 120 = some reached := by decide +kernel
example : refusal failedJob 1 = none := by decide +kernel
def normal := sample "pair :: proc() -> (int,int,bool) { return 3,4,true }\nf :: proc() -> int { a,b := pair() or_panic; return a+b }" "x := #run f()"
example : trial normal 120 200 = some [] := by decide +kernel

def report (s : String) : Option (Site × String) := do
  let ans ← Stops.completed s 120 240
  let .trapped p text := ans.result | none
  guard (ans.output.isEmpty && ans.shared.owners.isEmpty)
  return (p,text)

example : report (sample pair "a,b := pair() or_panic") =
  some (site (95,110),"unexpected failure\n  expression: pair()\n  procedure: main\n  error: false") := by
  decide +kernel
example : report (sample pair "a,b := pair( ) or_panic") =
  some (site (95,111),"unexpected failure\n  expression: pair( )\n  procedure: main\n  error: false") := by
  decide +kernel

def failing := sample pair "a,b := pair( ) or_panic"
def failureMessage := "unexpected failure\n  expression: pair( )\n  procedure: main\n  error: false"
theorem runtimeTrap : Stops.trap failing 120 240 failureMessage =
    some ([],site (95,111),0) := by decide +kernel
example : Stops.trap failing 120 240 "bounds" = none := by decide +kernel
example : Stops.trap failing 120 240
    "unexpected failure\n  expression: pair()\n  procedure: main\n  error: false" =
    none := by decide +kernel

end Production.Standard.Packages.Optional

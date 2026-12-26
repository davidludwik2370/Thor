import P3Stops
import P3PlaceProofs

namespace Production.Standard.Packages.Promoted
open PartC Flow Calls
open Calibration (trial diagnoses visit)
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def pre := "package main\nimport \"core:fmt\"\nPair :: struct { x: int, y: int }\n"
def program (line : String) (decl := "") := pre ++ decl ++ "main :: proc() { " ++ line ++ " }\n"
def perm := program "p :> Pair{3,4}; using p; x=7;fmt.println(x)"
def clash := program "p := Pair{3,4}; x:=9; using p;fmt.println(x)"
def conflict := program "p := Pair{3,4}; using p; x:=9;fmt.println(x)"
def both := program "p := Pair{3,4}; q:=Pair{7,8}; using p,q;fmt.println(x)"
def param := program "fmt.println(f(Pair{3,4}))" "f :: proc(using arg:Pair) -> int { x=7; return x+y }\n"
def other := program "fmt.println(f(Pair{3,4},2))" "f :: proc(using arg:Pair,x:int) -> int { return x+y }\n"
def tagged := program "@(unused) p:=Pair{3,4};using p;fmt.println(x)"
def folded := program "fmt.println(#run read(Pair{3,4}))" "read :: fn(using arg:Pair) -> int { return x+y }\n"
def two := program "p := Pair{3,4}; q:=Pair{7,8}; using p; if true {using q; fmt.println(x)};fmt.println(x)"
def reorder := program "p := Pair{3,4}; using p; p,x=Pair{1,2},y;fmt.println(p.x);fmt.println(p.y)"
def reversed := program "p := Pair{3,4}; using p; x,p=y,Pair{1,2};fmt.println(p.x);fmt.println(p.y)"
def twoArgs := program "p:=Pair{1,2}; t:=Tag{4}; using p,t; fmt.println(x+y+z)" "Tag :: struct { z:int }\n"

def site (p : Nat × Nat) : Site := ("/p/main.thor",p)
def denied (p : Nat × Nat) : Cause := ⟨"check","names-using",site p,[]⟩
def raw := include_str "fixtures/promotion/main.thor"
def edited := include_str "fixtures/promotion/edited.txt"
def output (xs : List (BitVec 64)) := xs.map Blocks.newline
def out := output [3,7,65,56,6,1,8,9,7,1,3,8]

theorem delivered : trial raw 240 1000 = some out := by decide +kernel
theorem afterEdit : trial edited 240 1000 = some out := by decide +kernel
theorem staged : trial folded 240 1000 = some (output [7]) := by decide +kernel
theorem sibling : trial two 240 1000 = some (output [7,3]) := by decide +kernel
theorem different : trial twoArgs 240 1000 = some (output [7]) := by decide +kernel
theorem lastField : trial reorder 240 1000 = some (output [4,2]) := by decide +kernel
theorem lastRecord : trial reversed 240 1000 = some (output [1,2]) := by decide +kernel

def permCause : Cause := ⟨"check","binding-immutable",site (107,108),[site (82,83)]⟩
theorem permError : diagnoses perm = some [permCause] := by decide +kernel

def clashCause : Cause := denied (104,109)
theorem clashError : diagnoses clash = some [clashCause] := by decide +kernel

def conflictCause : Cause := denied (107,108)
theorem conflictError : diagnoses conflict = some [conflictCause] := by decide +kernel

def bothCause : Cause := denied (112,117)
theorem bothError : diagnoses both = some [bothCause] := by decide +kernel

def paramCause : Cause := denied (100,101)
theorem paramError : diagnoses param = some [paramCause] := by decide +kernel

def otherCause : Cause := denied (81,84)
theorem otherError : diagnoses other = some [otherCause] := by decide +kernel

def taggedCause : Cause := ⟨"check","attr-unused",site (111,112),[site (92,93)]⟩
theorem taggedError : diagnoses tagged = some [taggedCause] := by decide +kernel

-- Do not treat an unknown schema or receiver as a vacuous success.
example : diagnoses (program "fmt.println(f(Pair{3,4}))"
    "f :: fn(using arg:$T) -> int { x+y }\n") = none := by decide +kernel
example : diagnoses (program "using missing;fmt.println(x)") = none := by decide +kernel

end Production.Standard.Packages.Promoted

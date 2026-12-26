import P3AttrProofs
import P3PlaceProofs
import P3PackageCases

namespace Production.Standard.Packages.Tagged
open PartC Flow
open Calibration (diagnoses trial)
open Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def raw := include_str "fixtures/attributes/main.thor"
def stdout (lines : List String) : List Effect :=
  lines.map (fun x => .io "stdout" (ThorFrontResolve.spelling (x ++ "\n")))
def out := stdout ["41","7"]
def shadow := substitute raw "when false { fmt.println(x) }" "if true { x := 9; fmt.println(x) }"
def used := substitute raw "when false" "if false"
def active := substitute raw "if false" "if true"
def invalid := substitute raw ".unused, " ".leak, "
def point (p : Nat × Nat) : Site := ("/p/main.thor",p)
def issue (rule : String) (primary : Nat × Nat) (related : List (Nat × Nat) := []) : Cause :=
  ⟨"check",rule,point primary,related.map point⟩
def reference := issue "attr-unused" (321,322) [(235,236)]
def path := issue "attr-no-alloc" (105,127) [(181,372),(342,349),(148,158)]
def label := issue "attr-ignore" (265,270)

-- All four source alternatives participate. The initializer still prints,
-- the ignored recommendation is not a ban on using y, and a different
-- local with the same spelling does not use the unused outer declaration.
theorem delivered : trial raw 160 500 = some out := by decide +kernel
example : trial shadow 160 500 = some (stdout ["41","9","7"]) := by decide +kernel
theorem dormant : diagnoses used = some [reference] := by decide +kernel
theorem reached : diagnoses active = some [path] := by decide +kernel
theorem badRule : diagnoses invalid = some [label] := by decide +kernel

def file (s : String) := "package main\n" ++ s ++ "\n"
def check (s : String) := diagnoses (file s)
def ok (s : String) := trial (file s) 120 220

example : check "main :: proc() { @(unused) x := 3; x = 2 }" =
    some [issue "attr-unused" (48,49) [(40,41)]] := by decide +kernel
example : check "main :: proc() { @(unused) x := 3; y := x; z := x }" =
    some [issue "attr-unused" (53,54) [(40,41)]] := by decide +kernel
example : check "main :: proc() { @(unused, unused) x := 3 }" =
    some [issue "attr-unused" (32,38)] := by decide +kernel
example : check "main :: proc() { @(unused) @(unused) x := 3 }" =
    some [issue "attr-unused" (42,48)] := by decide +kernel
example : check "main :: proc() { @(unused) x := 3; _ = x }" =
    some [issue "attr-unused" (52,53) [(40,41)]] := by decide +kernel
example : ok "main :: proc() { @(unused) row ~:= make([]int,3) }" = some [] := by decide +kernel
example : check "main :: proc() { @(unused) row := make([]int,3); delete(row) }" =
    some [issue "attr-unused" (69,72) [(40,43)]] := by decide +kernel
example : check "@(unused) f :: proc() {}\nmain :: proc() { cb := f; cb() }" =
    some [issue "attr-unused" (61,62) [(23,24)]] := by decide +kernel
example : ok "@(unused) f :: proc() {}\nmain :: proc() { when false { f() } }" =
    some [] := by decide +kernel
example : check "@(unused) size :: 3\nmain :: proc() { x := size }" =
    some [issue "attr-unused" (55,59) [(23,27)]] := by decide +kernel
example : check "@(unused) main :: proc() {}" =
    some [issue "attr-unused" (15,21)] := by decide +kernel
example : check "main :: proc() { @(vet_ignore={.immutable}) x :> 1; x = 2 }" =
    some [issue "binding-immutable" (65,66) [(57,58)]] := by decide +kernel
example : check "@(no_alloc) x :: 2\nmain :: proc() {}" =
    some [issue "attr-no-alloc" (13,24)] := by decide +kernel
example : check "main :: proc() { @(no_alloc) x := 3 }" =
    some [issue "attr-no-alloc" (30,41)] := by decide +kernel
example : check "@(no_alloc) f :: proc(cb: proc()) { cb() }\nmain :: proc() {}" =
    some [issue "attr-no-alloc" (49,53) [(30,55)]] := by decide +kernel
example : ok "f :: proc() {}\n@(no_alloc) main :: proc() { cb := f; cb() }" =
    some [] := by decide +kernel
example : check "f :: proc() { row ~:= make([]int, 2) }\n@(no_alloc) main :: proc() { cb := f; cb() }" =
    some [issue "attr-no-alloc" (27,49) [(72,96),(90,94)]] := by decide +kernel
example : ok "@(no_alloc) f :: proc() { f() }\nmain :: proc() {}" =
    some [] := by decide +kernel
example : check "@(no_alloc) f :: proc() { f(); row ~:= make([]int, 2) }\nmain :: proc() {}" =
    some [issue "attr-no-alloc" (44,66) [(30,68)]] := by decide +kernel
example : check "@(no_alloc) main :: proc() { @(unused) row ~:= make([]int, 2) }" =
    some [issue "attr-no-alloc" (42,74) [(33,76)]] := by decide +kernel
example : check "@(no_alloc) main :: proc() { x := make([]int,2); delete(x) }" =
    some [issue "attr-no-alloc" (47,60) [(33,73)]] := by decide +kernel

-- Entry facts are part of the graph node. The second call cannot reuse
-- the first proof when the Boolean argument changes.
def choose := "choose :: proc(x: bool) { if x { row ~:= make([]int,2) } }\n" ++
  "@(no_alloc) main :: proc() { choose(false)"
def adapter := "apply :: proc(f: proc()) { f() }\nleaf :: proc() {"
def caller := "}\n@(no_alloc) main :: proc() { apply(leaf) }"
example : ok (choose ++ " }") = some [] := by decide +kernel
example : check (choose ++ "; choose(true) }") =
    some [issue "attr-no-alloc" (46,67) [(92,130),(116,128)]] := by decide +kernel
example : ok (adapter ++ caller) = some [] := by decide +kernel
example : check (adapter ++ " row ~:= make([]int, 2) " ++ caller) =
    some [issue "attr-no-alloc" (63,85) [(108,130),(117,128),(40,43)]] := by decide +kernel
example : ok "@(no_alloc) main :: proc() { flag := false; if flag { row ~:= make([]int,2) } }" =
    some [] := by decide +kernel
example : check "@(no_alloc) main :: proc() { flag := false; flag = true; if flag { row ~:= make([]int,2) } }" =
    some [issue "attr-no-alloc" (80,101) [(33,105)]] := by decide +kernel

-- Transitive effects require the actual target. A missing vertex and
-- a successful closed recursive graph are observably different.
open Attributes (examine quiet)
def loc := point (1,2)
def slot := point (3,4)
example : examine [(("f",[]),[.enter loc ("g",[])])] ("f",[]) loc = none := by decide +kernel
example : examine [(("f",[]),[.enter loc ("g",[])]),(("g",[]),[.enter loc ("f",[])])]
    ("f",[]) loc = some none := by decide +kernel
example : quiet [(slot,{ignored := [.leakUnknown]})] (.uncertain [slot] true) = true := by decide +kernel
example : quiet [(slot,{ignored := [.leakUnknown]})] (.uncertain [slot,loc] true) = false := by decide +kernel
example : quiet [(slot,{ignored := [.leakUnknown]})] (.uncertain [slot] false) = false := by decide +kernel
example : quiet [(slot,{ignored := [.leakUnknown]})] (.confirmed slot) = false := by decide +kernel

end Production.Standard.Packages.Tagged

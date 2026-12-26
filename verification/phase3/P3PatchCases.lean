import P3NativeReplay
import P3RoutingCases

namespace Production.Delivery.Child.PatchTests
open PartC Routing Routing.Tests
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def plain := "if true { x := tick() }"
def short := "if true do x := tick()"
def site : Site := ("main.thor",40,41)
def localX : Local := ⟨"out", "x",10,21,site,false,true,none⟩
def single : Local := {localX with start := 11,stop := 22,wrap := some ⟨8,11,22⟩}
def fromText (text : String) (offset : Nat) : Bundle :=
  ⟨[("out",spelling text),("other",[1,2])],["opts"],[("icon",[3])],
    [(("out",offset,offset+1),site)],[]⟩
def diagnostic (p : Nat) : Row :=
  ⟨"error",some "out",some p,["'x' declared but not used"]⟩
def applyTo (src : Bundle) (l : Local) (ds : List Row) :=
  (repair src ds (fun f _ _ => if f == "out" then some l else none)).map Bundle.files

example : applyTo (fromText plain 10) localX [diagnostic 10] =
    some [("out",spelling "if true { x := tick()\n_ = 0\n }"),("other",[1,2])] := by decide +kernel
example : applyTo (fromText short 11) single [diagnostic 11,diagnostic 11] =
    some [("out",spelling "if true  {\nx := tick()\n_ = 0\n\n}"),("other",[1,2])] := by decide +kernel
example : applyTo (fromText plain 10) localX [diagnostic 10,diagnostic 9] = none := by decide +kernel
example : applyTo (fromText plain 10) localX [{diagnostic 10 with offset := none}] = none :=
  by decide +kernel
example : applyTo (fromText plain 10) localX [{diagnostic 10 with kind := "warning"}] = none :=
  by decide +kernel
example : applyTo (fromText plain 10) localX
    [{diagnostic 10 with messages := ["unrelated","'x' declared but not used"]}] = none :=
  by decide +kernel
example : applyTo (fromText plain 10) {localX with explicitVet := true} [diagnostic 10] = none :=
  by decide +kernel
example : applyTo (fromText plain 10) {localX with localProcedure := false} [diagnostic 10] = none :=
  by decide +kernel
example : applyTo (fromText plain 10) {localX with original := ("other",40,41)} [diagnostic 10] =
    none := by decide +kernel
example : applyTo (fromText plain 10) {localX with original := ("main.thor",39,41)} [diagnostic 10] =
    none := by decide +kernel
example : applyTo (fromText plain 10) {localX with stop := 24} [diagnostic 10] =
    none := by decide +kernel
example : applyTo (fromText plain 10) {localX with name := "y"} [diagnostic 10] =
    none := by decide +kernel
example : applyTo (fromText short 11) {single with wrap := some ⟨7,11,22⟩}
    [diagnostic 11] = none := by decide +kernel
example : rewrite (spelling "δο") 0 [⟨"out",.dummy 1,site⟩] = none := by decide +kernel
example : rewrite (spelling "do") 0 [⟨"out",.removeDo 0,site⟩,⟨"out",.dummy 1,site⟩] =
    none := by decide +kernel

def good := fromText plain 10
def fail : Capture := {status := .exit 1,stderr := [1]}
def success : Capture := {status := .exit 0}
def clean : Findings := ⟨[],[]⟩
def policy : Notice := ⟨"check","unused",site,[],"diagnostic"⟩
def promoted : Findings := ⟨[policy],[]⟩

example : (conclude false checking success [] promoted (fun _ => some good)).reply =
    .rejected [policy] := rfl
example : (conclude false checking fail [] clean (fun _ => some good)).reply =
    .edits good := by rfl
example : (conclude true checking fail [] promoted (fun _ => some good)).reply =
    .rejected [policy] := rfl
example : (conclude false (command "check" ["-vet-unused"]) fail [] promoted
    (fun _ => some good)).reply = .rejected [policy] := rfl
example : (conclude false (command "build" ["-warnings-as-errors"]) fail [] promoted
    (fun _ => some good)).reply = .rejected [policy] := rfl

end Production.Delivery.Child.PatchTests

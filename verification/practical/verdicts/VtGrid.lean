import VtPolicyChecks
import VtProjectChecks

namespace Practical.Verdicts.Grid
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases Rights

def outcome (i : Nat) : Outcome :=
  #[Outcome.clean,.trap,.abort,.opaque,.gap,.freed,.nilCall,.diverge][i]?.getD .gap

def explain : Replay.Finish → String
  | .exhausted => "closed"
  | .invariant => "alternative"
  | .unresolved => "pending"
  | .witnessed tr => "failure-" ++ String.intercalate "-" (tr.map (fun s => toString s.2.1))

def status (s : Scenario) (fuel : Nat) (other : Bool) : String :=
  let backup := if other then Alternative.Proof.table (table s .relative) else .absent
  let out := Alternative.output ⟨search s fuel,backup⟩
  s!"{explain out.answer} {out.reason.isSome}"

def mask (bits : Nat) : Notes where
  copies := if bits.testBit 0 then [root] else []
  piece := some (left,[if bits.testBit 1 then right else left])
  call := some ⟨[left,root],if bits.testBit 2 then 1 else 3,false⟩

def rows (bits : Nat) := (states.zipIdx.filter fun x => bits.testBit x.2).map Prod.fst

def heap (i : Nat) := match i with
  | 0 => active
  | 1 => retire active root.base
  | 2 => reissue active root.base 5
  | 3 => {active with shared := {active.shared with loans := [(left.base,1,true)]}}
  | 4 => {active with shared := {active.shared with pins := [(root.base,2)]}}
  | _ => (claim (retire active root.base) 3 5 value).2

def slot (i : Nat) := match i with
  | 0 => left
  | 1 => right
  | 2 => root
  | 3 => {root with owner := none}
  | 4 => {root with mutable := false}
  | 5 => {left with base := {left.base with offset := 2},size := 0}
  | 6 => {root with owner := some 6}
  | 7 => {root with size := 1}
  | _ => {left with base := {left.base with generation := 2}}

def audit (method : Method) (h : Heap) (w : Window) :=
  let ops : List Access := [.read w 0 0,.read w 0 1,.write w 0 1,
    .read w 1 1,.write w 0 2,.read w 0 3,.transfer w,.release w,.relocate w]
  String.join (ops.map (fun op => if check method notes h op then "1" else "0"))

def situation (p : Startup.Project) (i : Nat) (s : Scenario) :=
  let x := if i < 2 then p else InputChecks.sdk p
  let a : Startup.Audit := match i with
    | 1 => ⟨none,none⟩
    | 2 => ⟨Startup.selected p,none⟩
    | _ => InputChecks.recognized p
  let r := DeliveryChecks.inspect x a s
  let out := Report.render r DeliveryChecks.counts
  let label := match out.verdict with
    | .safe => "safe"
    | .undetermined => "pending"
    | .unsafeCode => "failure"
  s!"{label} {Report.status r} {out.trace.length} {out.gaps}"

def lines : IO Unit := do
  for a in [:8] do
    for b in [:8] do
      for c in [:8] do
        for fuel in [1,2,3,4] do
          for other in [false,true] do
            let s := Scenario.mk (outcome a) (outcome b) (outcome c)
            IO.println s!"paths {a} {b} {c} {fuel} {other} {status s fuel other}"
  for (m,k) in MethodChecks.methods.zipIdx do
    for row in [:32] do
      for hints in [:8] do
        IO.println s!"joins {k} {row} {hints} {Table.check (table {} m (rows row) (mask hints))}"
    for h in [:6] do
      for w in [:9] do
        IO.println s!"rights {k} {h} {w} {audit m (heap h) (slot w)}"
  if let some p := InputChecks.ok then
    for i in [:4] do
      for a in [:8] do
        for b in [:8] do
          IO.println s!"report {i} {a} {b} {situation p i {one := outcome a,zero := outcome b}}"

end Practical.Verdicts.Grid

#eval Practical.Verdicts.Grid.lines

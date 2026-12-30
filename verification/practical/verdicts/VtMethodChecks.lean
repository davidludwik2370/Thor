import VtCases

namespace Practical.Verdicts.MethodChecks
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases Rights
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

def methods := [Method.statement,.clone,.partition,.relative]
def proof (s : Scenario) (k : Method) (ns : Notes := notes) : Alternative.Review (machine s) :=
  ⟨search s 1,.table (table s k states ns)⟩

-- independent
#guard methods.all fun k =>
  (Search.result (proof {} k).primary).answer == .unresolved &&
  (Alternative.output (proof {} k)).answer == .invariant &&
  (Alternative.output (proof {} k)).visits == [.invariant] &&
  (Alternative.output (proof {zero := .freed} k)).answer == .unresolved &&
  (Alternative.output (proof {extra := .gap} k)).answer == .unresolved &&
  (Alternative.output (proof {one := .opaque} k)).answer == .unresolved
-- omitted
#guard methods.all fun k => states.all fun q => !Table.check (table {} k (states.erase q))
-- fresh
#guard !Alternative.check (Routes.route 0 [table {} .clone states {},table {} .relative states {}]) &&
  !Alternative.check (Routes.route 0 [table {} .statement (states.take 3),
    table {} .statement (states.drop 3)]) &&
  Alternative.check (Routes.route 0 [table {} .clone states {},table {} .relative])
-- workLimit
#guard Table.check (table {} .statement states notes 4091) &&
  !Table.check (table {} .statement states notes 4092) &&
  Alternative.check (Routes.route 4086 [table {} .clone states {},table {} .relative]) &&
  !Alternative.check (Routes.route 4087 [table {} .clone states {},table {} .relative])
-- renewal
#guard !Alternative.check (Routes.route 0 [table {} .clone states {} 4091,table {} .statement])
-- cycles
#guard !Table.check (table {extra := .diverge}) &&
  Table.check (table {extra := .diverge} .statement (states ++ [(empty,.loop)]))
-- copyRegion
#guard check .clone notes active (.read left 0 1) &&
  check .clone notes active (.write right 0 1) &&
  !check .clone {} active (.read left 0 1) &&
  !check .clone {copies := [left]} active (.read left 0 1) &&
  !check .clone notes (retire active root.base) (.read left 0 1) &&
  !check .clone notes (reissue active root.base 5) (.read left 0 1)
-- partition
#guard check .partition notes active (.write left 0 1) &&
  !check .partition {piece := some (left,[right,left])} active (.write left 0 1) &&
  !check .partition notes active (.write right 0 1) &&
  !check .partition notes active (.release root) &&
  !check .partition notes active (.write left 1 1)
-- argument
#guard check .relative notes active (.release root) &&
  !check .relative {call := some ⟨[right,root],0,true⟩} active (.release root) &&
  !check .relative {call := some ⟨[root],0,false⟩} active (.release root) &&
  !check .relative {call := some ⟨[root],1,true⟩} active (.read left 0 1) &&
  !check .relative notes active (.transfer left)
-- permissions
#guard methods.all fun k =>
  !check k notes active (.write {left with mutable := false} 0 1) &&
  !check k notes active (.write left 0 2) &&
  !check k notes active (.indirect none) && !check k notes active .unsupported &&
  !check k notes active (.read {left with base := {left.base with generation := 9}} 0 1)
-- selectionOrder
#guard (Routes.choose 0 [table {} .clone states {},table {} .partition,table {} .relative]).any
  (fun t => t.alreadySpent == 5 && t.method == .partition)

-- reissued
#guard let later := reissue active root.base 5
       let currentRoot := successor root 5
       !check .statement notes later (.release root) &&
         check .statement notes later (.release currentRoot) &&
         !check .relative notes later (.release currentRoot) &&
         check .relative {call := some ⟨[currentRoot],0,true⟩} later (.release currentRoot)

theorem both : (Search.result (search {})).answer = .exhausted ∧
    (Search.result (search {} 1)).answer = .unresolved ∧
    Safe (memory (machine {})) := by
  have other := Alternative.independent (r := proof {} .relative) (by decide +kernel)
  exact ⟨by decide +kernel,other.1,other.2.2.2⟩

end Practical.Verdicts.MethodChecks

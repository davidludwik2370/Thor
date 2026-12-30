import VtCases

namespace Practical.Verdicts.PathChecks
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Cases Vetting.Replay
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

-- twoStarts
#guard (log {}).visits == [.fork,.fork,.ended,.ended,.ended] &&
  (log {}).answer == .exhausted &&
  (log {one := .trap,zero := .abort}).answer == .exhausted
-- missingStart
#guard (Search.result {(search {}) with domain := none}).answer == .unresolved &&
  !Table.check (table {} .statement (states.erase (empty,.extra))) &&
  !Table.check (table {} .statement (states.erase (empty,.initial)))
-- firstLast
#guard (log {extra := .gap}).visits == [.fork,.fork,.ended,.ended,.blocked] &&
  (log {extra := .gap}).answer == .unresolved &&
  (log {one := .opaque}).visits == [.fork,.fork,.blocked,.ended,.ended] &&
  (log {one := .opaque}).answer == .unresolved
-- metered
#guard (log {} 3).answer == .unresolved && (log {} 4).answer == .exhausted &&
  (log {one := .diverge} 8).answer == .unresolved &&
  (log {zero := .nilCall} 1).answer == .unresolved &&
  (log {zero := .nilCall} 2).answer == .witnessed [site 1,site 2]
-- onSecondStart
#guard (log {extra := .nilCall}).answer == .witnessed [site 4]
def bad : Scenario := {one := .opaque,zero := .freed}
def trace := [site 1,site 2,site 5]
-- afterGap
#guard (log bad).answer == .witnessed trace && (log bad).reason.isSome &&
  (log bad).visits == [.fork,.fork,.blocked,.violation trace]

def replay (a : List Nat) (tr : List Site) (x := Cases.main) :=
  Path.witness (machine bad) ⟨x,a,0⟩ tr
-- exactPrefix
#guard replay [0,0] trace && replay [0,0] [site 5] && !replay [0,1] trace &&
  !replay [0,0,0] trace && !replay [0,0] trace another &&
  !replay [0,0] trace ⟨[],[256]⟩
-- wrongEvent
#guard !replay [0,0] [] && !replay [0,0] [site 2,site 1,site 5] &&
  !replay [0,0] [site 1,site 1,site 5] && !replay [0,0] [site 1,site 2] &&
  !replay [0] [site 1,site 2] && !replay [0] [site 3]
-- liveAndRetired
#guard !Table.check (table bad) &&
  !Table.check (table {zero := .freed}) &&
  !Table.check (table {zero := .freed} .statement (states ++ [(retire active root.base,.read)]))

theorem fault : Failure (memory (machine bad)) trace :=
  Search.failed (s := search bad) (by decide +kernel)

theorem noApproval (other : Alternative.Proof (machine bad)) : ¬Alternative.check other :=
  fun supported => incompatible (Alternative.sound supported) fault

-- A missing branch cannot be designated as deterministic.
theorem realFork (p : Probe.Plan (machine bad)) : p.fork PC.branch := by
  rcases p.covers PC.branch 1 with h|h
  · contradiction
  · exact h.1

theorem cannotDrop (e : Search.Enumeration (machine bad)) :
    ((empty,PC.extra),[]) ∈ Search.points (machine bad) e.examples :=
  e.full _ ⟨["any"],[],emptyInput,rfl⟩

-- Exact cap and the first pending task. Repeated entries exercise the
-- actual public queue on feasible roots, with no manual visit log.
def many (n : Nat) (s : Scenario := {}) : Queue.Log :=
  Queue.review (plan s) 5 (List.replicate n ((empty,PC.extra),[]))

-- lastVisit
#guard (many 16).answer == .exhausted && (many 16).visits.length == 31 &&
  (many 17).answer == .unresolved && (many 17).visits.length == 33 &&
  (many 17).visits.getLast? == some .budget

end Practical.Verdicts.PathChecks

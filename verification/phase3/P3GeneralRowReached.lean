import P3GeneralRowActuals

namespace Production.Standard.General.History.Origins.Storage.Source
open Contracts.Rows.Caller
set_option autoImplicit false

def check (program : Program) (depth steps : Nat) (code : List Op) : Option Storage.Path := do
  let b ← path program.plans (invoke program.helpers) steps code
  let _ ← b.receipt.events.mapM (link program depth code)
  return b

def fromSource (w : ThorShipReads.World) (p : PartC.Platform) (i : Production.Origins.Prepared)
    (scan depth steps : Nat) : Option (Program × List Storage.Path) := do
  let program ← select w p i scan
  guard (!program.plans.isEmpty)
  let branches ← program.plans.mapM (check program depth steps)
  return (program,branches)

variable {program : Program} {depth steps : Nat} {code : List Op} {branch : Storage.Path}

theorem everyEntry (hit : check program depth steps code = some branch) :
    path program.plans (invoke program.helpers) steps code = some branch ∧
    ∀ entry ∈ branch.receipt.events, ∃ xs, link program depth code entry = some xs := by
  obtain ⟨b,record,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨rows,all,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  refine ⟨record,?_⟩
  intro entry member
  obtain ⟨j,chosen⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨num,order⟩ := position all
  have small : j < rows.length := num ▸ (List.getElem?_eq_some_iff.mp chosen).choose
  have result := order j
  rw [chosen,List.getElem?_eq_getElem small] at result
  exact ⟨_,result⟩

theorem coverage {w p i scan rs}
    (hit : fromSource w p i scan depth steps = some (program,rs)) :
    select w p i scan = some program ∧
    Vetting.Safe (Flow.memory (machine program.plans (invoke program.helpers))) ∧
    program.plans.length = rs.length ∧
    ∀ j : Nat, program.plans[j]?.bind (check program depth steps) = rs[j]? := by
  obtain ⟨z,found,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,nonempty,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ys,mapped,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have order := position mapped
  refine ⟨found,allPaths ?_ ?_,order⟩
  · intro no
    simp [no,guard,failure] at nonempty
  intro one mem
  obtain ⟨j,chosen⟩ := List.mem_iff_getElem?.mp mem
  have small : j < rs.length := order.1 ▸ (List.getElem?_eq_some_iff.mp chosen).choose
  have result := order.2 j
  rw [chosen,List.getElem?_eq_getElem small] at result
  have ok : check program depth steps one = some rs[j] := result
  have run := (oneHistory (receiptOf (everyEntry ok).1).1).1
  exact ⟨steps,_,(Recorded.exactTrace run).1⟩

end Production.Standard.General.History.Origins.Storage.Source

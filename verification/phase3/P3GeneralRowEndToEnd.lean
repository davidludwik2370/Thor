import P3GeneralRowPrefixes
import P3GeneralRowAllocated

namespace Production.Standard.General.History.Origins.Storage.Growth
open Contracts.Rows.Caller
set_option autoImplicit false

-- A single premise about the source, with no extra choice of a path
-- language, ownership labels, claimed cleanup or terminal answer.
theorem selectedProgram {w p i scan depth steps program branches}
    (ok : replayFiles w p i scan depth steps = some (program,branches)) :
    (∀ more effects, Flow.resolve w effects (Packages.extend more p i) =
      Flow.resolve w effects (.accept (runtime program.helpers program.plans))) ∧
    Vetting.Safe (Flow.memory (machine program.plans (invoke program.helpers))) ∧
    program.plans.length = branches.length ∧
    ∀ (j : Nat) code, program.plans[j]? = some code →
      ∃ b, branches[j]? = some b ∧
        Source.check program depth steps code = some b ∧
        check code [] b.receipt.events = some () ∧
        let e := invoke program.helpers
        let label := labels program.plans e code
        let q := beginState program.plans e code
        Safety.Proper label (fun s => s = q) ∧
        (∃ k, Safety.Recorded label q b.receipt.events k ∧
          Flow.first (m := machine program.plans e) k = .inl (.returned []) ∧
          k.1.shared = b.receipt.result.shared) ∧
        (∀ (n : Nat) r names tail site v, b.receipt.events.drop n = (r,names)::tail →
          (site,v) ∈ names → Pure.Settlement.Fate (fun _ => False)
            (Production.origin v.base) (tail.map Prod.fst)) := by
  obtain ⟨ran,allocations⟩ := sourceHistory ok
  obtain ⟨read,safe,len,order⟩ := Source.coverage ran
  have linked := (Source.selected read).1
  refine ⟨Packages.rowSelected linked,safe,len,?_⟩
  intro j code plan
  have small : j < branches.length := len ▸ (List.getElem?_eq_some_iff.mp plan).choose
  have atIndex := List.getElem?_eq_getElem small
  have hit := order j
  rw [plan,atIndex] at hit
  have branch : Source.check program depth steps code = some branches[j] := hit
  have receipt := (receiptOf (Source.everyEntry branch).1).1
  obtain ⟨k,full,done,heap,_⟩ := exactLabels receipt
  exact ⟨_,atIndex,branch,checked allocations plan atIndex,proper receipt,⟨k,full,done,heap⟩,
    fun _ _ _ _ _ _ atStep bound => Pure.Settlement.noOutput receipt atStep bound⟩

end Production.Standard.General.History.Origins.Storage.Growth

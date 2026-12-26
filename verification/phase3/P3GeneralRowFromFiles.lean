import P3GeneralRowStores

namespace Production.Standard.General.History.Origins.Storage
open Contracts.Rows.Caller Agreement
set_option autoImplicit false

structure Path where
  receipt : Receipt
  installations : Names

def path (plans : Scripts) (e : Entry) (steps : Nat) (code : List Op) : Option Path := do
  let rt ← checkOne plans e steps code
  let xs ← collect code [] rt.events
  return ⟨rt,xs⟩

def fromFiles (w : ThorShipReads.World) (p : PartC.Platform) (i : Production.Origins.Prepared)
    (scan steps : Nat) : Option (List Path) := do
  let .accepted hs plans ← Packages.rowDecision w p i scan | none
  guard (!plans.isEmpty)
  plans.mapM (path plans (invoke hs) steps)

variable {plans : Scripts} {e : Entry} {steps : Nat} {code : List Op} {one : Path}

theorem receiptOf (ok : path plans e steps code = some one) :
    checkOne plans e steps code = some one.receipt ∧
    collect code [] one.receipt.events = some one.installations := by
  obtain ⟨rt,found,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨xs,stored,more⟩ := Option.bind_eq_some_iff.mp more
  cases more
  exact ⟨found,stored⟩

theorem allPathsChecked {w p i scan rs} (ok : fromFiles w p i scan steps = some rs) :
    ∃ hs scripts, Packages.rowDecision w p i scan = some (.accepted hs scripts) ∧
      Vetting.Safe (Flow.memory (machine scripts (invoke hs))) ∧
      scripts.length = rs.length ∧
      ∀ j : Nat, scripts[j]?.bind (path scripts (invoke hs) steps) = rs[j]? := by
  unfold fromFiles at ok
  obtain ⟨j,selected,done⟩ := Option.bind_eq_some_iff.mp ok
  cases j with
  | invalid => contradiction
  | accepted hs scripts =>
    obtain ⟨_,nonempty,mapped⟩ := Option.bind_eq_some_iff.mp done
    have order := position mapped
    refine ⟨hs,scripts,selected,allPaths ?_ ?_,order⟩
    · rintro rfl; contradiction
    intro code mem
    obtain ⟨k,chosen⟩ := List.mem_iff_getElem?.mp mem
    have bound := (List.getElem?_eq_some_iff.mp chosen).choose
    have small : k < rs.length := order.1 ▸ bound
    have eq := order.2 k
    rw [chosen,List.getElem?_eq_getElem small] at eq
    have found : path scripts (invoke hs) steps code = some rs[k] := eq
    have run := (oneHistory (receiptOf found).1).1
    exact ⟨steps,_,(Recorded.exactTrace run).1⟩

end Production.Standard.General.History.Origins.Storage

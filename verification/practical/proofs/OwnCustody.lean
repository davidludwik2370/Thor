import OwnExamples
import P3GeneralSpecCustody

namespace Practical.Own.Custody
open PartC Production Production.Standard.General
open Spec.Custody Agreement Agreement.Cases Examples
set_option autoImplicit false

-- Reassigning a row does not settle the old owner. Track the exact removed
-- range, independently of the size of the inserted range and any suffix.
theorem removed {a b i count freshItems h change later escaping w}
    (ok : replacement a b i count freshItems h change later escaping)
    (old : w ∈ (a.items.drop i).take count) :
    owed h (change ++ later) escaping (Production.origin w.base) := by
  obtain ⟨_,_,_,_,_,_,_,displaced,edited,accounted,_⟩ := ok
  unfold edit at edited
  by_cases fits : i + count ≤ a.items.length
  · simp [guard,fits] at edited
    exact accounted w (edited.2 ▸ old)
  · simp [guard,fits] at edited
    contradiction

-- With no further action outstanding, the actual generation must leave as
-- a whole owner. A view or a different generation cannot discharge the debt.
theorem outstanding {h r es} :
    owed h [] es r ↔ ∃ w ∈ es, w.base = r ∧ w.owns h.shared := by
  constructor
  · intro ok
    cases ok with
    | result esc => exact esc
  · exact fun esc => .result esc

theorem returned {s f d es} (ok : settlement s f es) (mem : d ∈ receipts s f)
    (noLater : f.later = []) :
    ∃ w ∈ es, w.base = d.generation ∧ w.owns f.after.shared := by
  have debt := ok d mem
  rw [noLater] at debt
  exact outstanding.mp debt

theorem caller_cases :
    settlement owned (finishFrame [paid]) [] ∧
    settlement owned (finishFrame []) [pair.1] ∧
    ¬settlement owned (finishFrame []) [] ∧
    ¬settlement owned (finishFrame []) [arg.allocation] := by
  have single : ∀ xs, receipts owned (finishFrame xs) =
      [Pure.Debt.mk pair.1.base (Standard.General.Control.Cases.site 4)] := fun _ => rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro d mem
    rw [single] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .freed (w := pair.1) rfl rfl
  · intro d mem
    rw [single] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .result ⟨pair.1,List.mem_singleton_self _,rfl,rfl,rfl,⟨5,rfl,rfl⟩,
      Pilot.encode 4,rfl,rfl⟩
  · intro ok
    obtain ⟨_,bad,_⟩ := returned ok (by rw [single]; exact List.mem_singleton_self _) rfl
    exact List.not_mem_nil bad
  · intro ok
    obtain ⟨w,mem,_,title⟩ := returned ok (by rw [single]; exact List.mem_singleton_self _) rfl
    obtain rfl := List.mem_singleton.mp mem
    exact absurd title.1 (by decide)

def block := claim pair.2 9 8 (Pilot.encode 3)
def rows (xs : List Window) : Inventory := ⟨x,none,1,xs⟩

theorem displaced_case :
    replacement (rows [block.1]) (rows []) 0 1 [] block.2 [] [] [block.1] ∧
    ¬replacement (rows [block.1]) (rows []) 0 1 [] block.2 [] [] [] := by
  have title : block.1.owns block.2.shared :=
    ⟨rfl,rfl,⟨8,rfl,rfl⟩,Pilot.encode 3,rfl,rfl⟩
  have present : x.allocation.present block.2.shared :=
    ⟨Pilot.encode 4,rfl,Nat.le_refl 8⟩
  have before : valid block.2 (rows [block.1]) := by
    refine ⟨rfl,present,Nat.le_refl 1,by simp [rows],?_,fun _ => by simp [rows]⟩
    intro w mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨title,by decide,fun _ => by simp [rows]⟩
  have after : valid block.2 (rows []) :=
    ⟨rfl,present,Nat.zero_le _,by simp [rows],by simp [rows],fun _ => by simp [rows]⟩
  constructor
  · refine ⟨trivial,by simp [History.authorized],before,after,rfl,rfl,rfl,
      [block.1],rfl,?_,by simp⟩
    intro w mem
    obtain rfl := List.mem_singleton.mp mem
    exact .result ⟨block.1,List.mem_singleton_self _,rfl,title⟩
  · intro ok
    have debt := removed (w := block.1) ok (by simp [rows])
    obtain ⟨_,bad,_⟩ := outstanding.mp debt
    exact List.not_mem_nil bad

end Practical.Own.Custody

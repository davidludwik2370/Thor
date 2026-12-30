import FnCoverage

namespace Practical.CheckedFn.Cycles
open PartC Production Production.Standard Production.Standard.General History Safety Flow
open Practical.Cleanup Kernel
set_option autoImplicit false

variable {m : Machine}
abbrev RowAt (m : Machine) := Config m × Pure.Ledger

-- Comparing only code positions would merge heaps with different
-- generations or outstanding obligations. A key must identify both.
structure Key (m : Machine) where
  same : RowAt m → RowAt m → Bool
  faithful : ∀ a b, same a b = true ↔ a = b

def members (key : Key m) (rows : List (RowAt m)) : Region m :=
  fun q ds => rows.any fun b => key.same (q,ds) b

def table (key : Key m) (r : Rules m) (q : Config m) (rows : List (RowAt m)) (fuel : Nat) :=
  let heads := members key rows
  walk r q.1 heads fuel q [] && rows.all fun a => walk r q.1 heads (fuel+1) a.1 a.2

theorem accurate {key : Key m} {rows : List (RowAt m)} {q ds} :
    members key rows q ds ↔ (q,ds) ∈ rows := by
  simp [members,List.any_eq_true,key.faithful]

theorem closed {key : Key m} {r q rows fuel} (ok : table key r q rows fuel) :
    accepts r q := by
  obtain ⟨enter,each⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨members key rows,⟨_,enter⟩,fun s ds ins =>
    ⟨_,List.all_eq_true.mp each (s,ds) (accurate.mp ins)⟩⟩

-- Executable certificates can differ between admissible entries.
theorem family {I : Type} {key : Key m} {s : Coverage.Source m I} {xs : List I}
    {cert : I → List (RowAt m)} {n : Nat}
    (each : ∀ i, s.valid i ↔ i ∈ xs)
    (ok : !xs.isEmpty && xs.all fun i => table key s.rules (s.beginAt i) (cert i) n) :
    Coverage.accept s := by
  obtain ⟨ne,all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,fun i legal => closed (List.all_eq_true.mp all i ((each i).mp legal))⟩
  cases xs with
  | nil => contradiction
  | cons i more => exact ⟨i,(each i).mpr List.mem_cons_self⟩

end Practical.CheckedFn.Cycles

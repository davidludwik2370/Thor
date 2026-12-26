import RustEffectTransport
import CargoBinding

namespace Production.Standard.Final.Binding.Effects
open Boundary Boundary.Contracts RustOps Provision
set_option autoImplicit false

-- Derive the production execution result from the independent machine.
-- The start must be the actual start of the very body that typechecked.
-- The comparison must account for every successor and mandatory path.
noncomputable def meaning (m : Machine) (q : m.State) : Option (Outcomes Trace) := by
  classical
  exact if m.Defined q ∧ (∃ t, (m.outcomes q).may t) then some (m.outcomes q) else none

theorem transport {m n : Machine} {R : m.State → n.State → Prop}
    (h : Match m n R) {q r} (eq : R q r) : meaning m q = meaning n r := by
  have same : m.Defined q ↔ n.Defined r := ⟨h.defined eq,h.symm.defined eq⟩
  unfold meaning
  rw [propext same,h.behavior eq]

def Implements (r : Rust.Primitives) (k : Kit) (c : Crate) (b : r.Body)
    (disk : PartC.Tree) (a : PartC.Attempt) (x : PartC.Input) (m : Machine) (q : m.State) :=
  let actual := Rust.machine r ⟨k,.binary c,b⟩
  ∃ rel : m.State → r.Registers → Prop, Match m actual rel ∧ rel q (r.enter b c disk a x)

theorem execution {r : Rust.Primitives} {k c b disk a x} {m : Machine} {q : m.State}
    (body : r.typecheck k (.binary c) = some b)
    (agree : Implements r k c b disk a x m q) :
    RustOps.execution (Rust.language r) k c disk a x = meaning m q := by
  classical
  obtain ⟨rel,pair,start⟩ := agree
  have typed : (Rust.language r).elaborate k (.binary c) =
      some (⟨k,.binary c,b⟩ : Rust.Typed r) := by
    simp [Rust.language,Rust.elaborate,body]
  unfold RustOps.execution
  rw [typed,transport pair start]
  rfl

-- Finite pure calls in an otherwise empty process have only one
-- observable effect. The initial file view belongs to the host.
def terminal (code : Int) : Machine where
  State := Snapshot
  visible := id
  step _ op := .exit code = op
  required _ _ _ := True

theorem terminalResult (s : Snapshot) (code : Int) :
    ∃ out, meaning (terminal code) s = some out ∧
      ∀ t, out.may t ↔ t = CargoPilot.statusTrace s code := by
  have live : (terminal code).Defined s := by
    intro q _
    refine ⟨⟨.exit code,rfl⟩,?_⟩
    intro i hit
    change RustOps.Step.exit code = i at hit
    subst i; rfl
  have only := CargoPilot.onlyExit (terminal code) s code (fun _ => Iff.rfl)
  refine ⟨(terminal code).outcomes s,?_,only⟩
  exact ite_eq_left ⟨live,_,(only _).mpr rfl⟩

end Production.Standard.Final.Binding.Effects

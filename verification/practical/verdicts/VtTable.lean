import VtRegion

namespace Practical.Verdicts.Table
open PartC Production Production.Standard Flow Vetting
set_option autoImplicit false

open Rights
variable {m : Machine}

-- Each block is a join. Flattening preserves alternatives and duplicate
-- program counters with different heaps. Each concrete state must pass
-- the common check, even if another state reaches the same instruction.
structure Row (m : Machine) where
  states : List (Config m)
  notes : Config m → Notes := fun _ => {}

structure Table (m : Machine) where
  plan : Probe.Plan m
  roots : Search.Enumeration m
  method : Method
  rows : List (Row m)
  same : Config m → Config m → Bool
  faithful : ∀ a b, same a b → a = b
  alreadySpent : Nat := 0

def cover (t : Table m) (q : Config m) :=
  t.rows.any fun row => row.states.any (t.same q)

def work (t : Table m) := t.alreadySpent + (t.rows.flatMap Row.states).length
def budget := 4096

def check (t : Table m) :=
  let all := Search.points m t.roots.examples
  decide (work t ≤ budget) && !all.isEmpty && all.all (fun p => cover t p.1) &&
  t.rows.all fun row => row.states.all fun q =>
    Region.visit t.plan t.method q (row.notes q) (cover t)

variable {t : Table m} {q : Config m}

theorem member (h : cover t q) : ∃ r ∈ t.rows, q ∈ r.states := by
  obtain ⟨a,inside,hit⟩ := List.any_eq_true.mp h
  obtain ⟨b,there,ok⟩ := List.any_eq_true.mp hit
  exact ⟨a,inside,t.faithful _ _ ok ▸ there⟩

theorem limit (ok : check t) : work t ≤ 4096 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1

theorem everyStart (ok : check t) (entered : Entry m q) : cover t q := by
  simp only [check,Bool.and_eq_true] at ok
  exact List.all_eq_true.mp ok.1.2 (q,[]) (t.roots.full _ entered)

theorem everyArm (ok : check t) {r} (inside : r ∈ t.rows) (here : q ∈ r.states) :
    Region.visit t.plan t.method q (r.notes q) (cover t) :=
  List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 r inside) q here

theorem region (ok : check t) : Nonempty (Region.Symbolic m) := by
  have h := ok
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at h
  have nonempty : Search.points m t.roots.examples ≠ [] := by
    intro eq
    have no := h.1.1.2
    rw [eq] at no
    contradiction
  obtain ⟨⟨_,_⟩,inside⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨args,stdin,bytes,hit⟩ := Search.entry inside
  refine ⟨⟨t.plan,t.method,⟨args,stdin⟩,Option.isSome_iff_exists.mpr
    ⟨_,Path.admitIff.mpr ⟨bytes,hit⟩⟩,cover t,fun _ => everyStart ok,?_⟩⟩
  intro q here
  obtain ⟨r,mem,visit⟩ := member here
  exact ⟨_,everyArm ok mem visit⟩

theorem sound (ok : check t) : Safe (memory m) := by
  obtain ⟨s⟩ := region ok
  exact Region.allLengths s

theorem omitted (entered : Entry m q) (missing : ¬cover t q) : ¬check t :=
  fun ok => missing (everyStart ok entered)

theorem spent (over : 4096 < work t) : ¬check t :=
  fun ok => Nat.not_le.mpr over (limit ok)

end Practical.Verdicts.Table

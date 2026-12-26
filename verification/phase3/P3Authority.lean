import P3Storage

namespace Production.Authority
open PartC
set_option autoImplicit false

-- Include references that outlive their owners in an invocation.
-- An old handle in a closure, in an argument, or in a heap cell must
-- never be mistaken for the first allocation in a recycled slot.
def handles (v : Value) := v.references.map Prod.snd

def exposed (s : Shared) (args : List Value) : List Ref :=
  (s.objects.flatMap fun (r,v) => r :: handles v) ++
  s.owners.map Prod.fst ++ s.loans.map Prod.fst ++ s.pins.map Prod.fst ++
  (s.callbacks.flatMap fun (r,_,saved) => r :: saved) ++ args.flatMap handles

def enter (s : Shared) (args : List Value) : Heap :=
  ⟨s,1 + ((exposed s args).map Ref.generation).foldr max 0⟩

theorem bounded {xs : List Nat} {i} (mem : i ∈ xs) :
    i ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with eq | more
    · subst i; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih more) (Nat.le_max_right _ _)

theorem exposedBefore {s args r} (inside : r ∈ exposed s args) :
    r.generation < (enter s args).next := by
  have h := bounded (List.mem_map_of_mem (f := Ref.generation) inside)
  unfold enter; dsimp; omega

theorem ready (s args) : Fresh (enter s args) := by
  intro p mem
  apply exposedBefore (s := s) (args := args)
  unfold exposed
  repeat apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨p,mem,List.mem_cons_self⟩

theorem notResurrected {s args r} (inside : r ∈ exposed s args) (slot ticket v) :
    ¬sameAllocation (claim (enter s args) slot ticket v).1.base r := by
  intro same
  exact (Nat.ne_of_lt (exposedBefore inside)) same.2.symm

-- Releasing and moving are checked at the same authority boundary.
-- Low-level release is a store operation and does not check permissions.
def CanEnd (h : Heap) (w : Window) :=
  w.owns h.shared ∧ freeOfLoans h.shared w.base

inductive End : Heap → Window → Heap → Prop where
  | release {h w} (ready : CanEnd h w) : End h w (retire h w.base)
  | relocate {h w} (ready : CanEnd h w) (slot ticket v) :
      End h w (replaceBlock h w.base slot ticket v).2

theorem needsAuthority {h w k} (done : End h w k) : CanEnd h w := by
  cases done <;> assumption

theorem ownerLive {h w} (ready : CanEnd h w) : live h.shared w.base := by
  obtain ⟨v,entry,_⟩ := ready.1.2.2.2
  have mem : (w.base,v) ∈ h.shared.objects := by
    generalize h.shared.objects = xs at *
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      by_cases eq : w.base = x.1
      · simp [List.lookup,eq] at entry
        exact List.mem_cons.mpr (.inl (by cases x; simp_all))
      · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using entry))
  exact ⟨_,mem,rfl,rfl⟩

theorem revoked {h w k aliasRef} (fresh : Fresh h) (done : End h w k)
    (same : sameAllocation w.base aliasRef) : ¬live k.shared aliasRef := by
  cases done with
  | release =>
    intro yes
    exact ((releasedViews ..).mp yes).2 same
  | relocate ready => exact revokeAllViews fresh (ownerLive ready) same _ _ _

def start (h : Heap) (slot : Nat) (w : Window) (created : Bool) :=
  if created then
    {h with shared := {h.shared with pins := (w.base,slot)::h.shared.pins}}
  else h

def join (h : Heap) (slot : Nat) (r : Ref) :=
  {h with shared := {h.shared with pins := h.shared.pins.erase (r,slot)}}

theorem failedStart (h slot w) : start h slot w false = h := rfl
theorem matchingJoin (h slot w) : join (start h slot w true) slot w.base = h := by
  simp [start,join]

theorem exclusive {h w k aliasRef slot} (held : (aliasRef,slot) ∈ h.shared.pins)
    (same : sameAllocation aliasRef w.base) : ¬End h w k := by
  intro yes
  exact (needsAuthority yes).2.2 _ held same

theorem unjoined {h w slot aliasRef} (same : sameAllocation aliasRef.base w.base) (k) :
    ¬End (start h slot aliasRef true) w k :=
  exclusive (slot := slot) List.mem_cons_self same

theorem wrongJoin {h w slot other} (ne : other ≠ slot) (k) :
    ¬End (join (start h slot w true) other w.base) w k := by
  apply exclusive (slot := slot) (aliasRef := w.base) _ ⟨rfl,rfl⟩
  simp [start,join,Ne.symm ne]

end Production.Authority

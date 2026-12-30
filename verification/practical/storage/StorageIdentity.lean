import OwnSource
import P3GeneralReserveFrame

/- The identity projected to Own.Path contains both a physical generation
   and the ticket observed when the reference was produced. Neither a
   copied view nor an address reused by an allocator acquires a new ticket.
   This is a mathematical encoding, never a machine-size hash. -/
namespace Practical.Storage
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Practical.Own
set_option autoImplicit false

def pack (x y : Nat) := (x+y)*(x+y)+x

theorem pack_lt {a b c d : Nat} (lt : a+b < c+d) : pack a b < pack c d := by
  have m := Nat.mul_le_mul lt lt
  rw [Nat.succ_mul, Nat.mul_succ] at m
  unfold pack
  omega

theorem pack_eq {a b c d : Nat} : pack a b = pack c d ↔ a = c ∧ b = d := by
  constructor
  · intro eq
    have same : a+b = c+d := by
      rcases Nat.lt_trichotomy (a+b) (c+d) with l|e|r
      · exact (Nat.ne_of_lt (pack_lt l) eq).elim
      · exact e
      · exact (Nat.ne_of_lt (pack_lt r) eq.symm).elim
    unfold pack at eq
    rw [same] at eq
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

def token (t : Option Nat) := t.elim 0 Nat.succ

def identity (r : Ref) (t : Option Nat) : Owner :=
  pack (pack r.object r.generation) (token t)

theorem identity_eq {x y : Ref} {a b : Option Nat} :
    identity x a = identity y b ↔ origin x = origin y ∧ a = b := by
  cases x; cases y; cases a <;> cases b <;>
    simp [identity,pack_eq,token,origin,and_assoc]

def idOf (a : AccessPath) := identity a.allocation.base a.epoch

-- Enumerate from the object table, never the selected alias list. A
-- static object without a ticket still needs a real base in this heap.
def inventory (h : Heap) : List Owner :=
  h.shared.objects.filterMap fun (r,_) =>
    if r.offset = 0 then some (identity r (h.shared.owners.lookup r)) else none

theorem inventory_iff {h : Heap} {a : AccessPath} :
    idOf a ∈ inventory h ↔ a.current h ∧
      ∃ v, h.shared.objects.lookup (origin a.allocation.base) = some v := by
  constructor
  · intro mem
    obtain ⟨⟨r,v⟩,inside,eq⟩ := List.mem_filterMap.mp mem
    dsimp only at eq
    split at eq
    · rename_i z
      have base : origin r = r := by simp [origin, ← z]
      obtain ⟨same,t⟩ := identity_eq.mp (Option.some.inj eq)
      rw [base] at same
      unfold AccessPath.current
      rw [← same]
      refine ⟨t,?_⟩
      generalize h.shared.objects = xs at inside ⊢
      induction xs with
      | nil => contradiction
      | cons x xs ih =>
        simp only [List.lookup]
        split
        · exact ⟨_,rfl⟩
        · rename_i neq
          exact ih ((List.mem_cons.mp inside).resolve_left (by rintro rfl; simp at neq))
    · contradiction
  · rintro ⟨cur,v,found⟩
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    apply List.mem_filterMap.mpr
    refine ⟨(origin a.allocation.base,v),by rw [eq]; simp,?_⟩
    unfold AccessPath.current at cur
    simp only [origin, ↓reduceIte] at cur ⊢
    rw [cur]
    rfl

def selected (h : Heap) (a : AccessPath) : Own.Path where
  chosen := some (idOf a)
  life o := if o ∈ inventory h then .live else .dead
  view := a.allocation.owner.isNone

theorem covers_selected {h : Heap} {a : AccessPath} :
    Covers (snapshot (selected h a)) (selected h a) := by
  apply exact_path
  intro o _
  simp [selected]
  split <;> decide

theorem live_iff {h : Heap} {a : AccessPath} :
    (selected h a).life (idOf a) = .live ↔ a.current h ∧
        ∃ v, h.shared.objects.lookup (origin a.allocation.base) = some v := by
  simp [selected,inventory_iff]

-- A stale alias is representable. The geometric invariant is about the
-- byte range at its saved origin, regardless of the current ticket.
def Fits (h : Heap) (a : AccessPath) :=
  ∀ v, h.shared.objects.lookup (origin a.allocation.base) = some v →
    a.allocation.base.offset + a.allocation.size ≤ v.bits.length

theorem binding {h : Heap} {a : AccessPath} (fit : Fits h a) :
    Own.Source.Binding h (selected h a) (idOf a) a := by
  refine ⟨rfl,fun alive => (live_iff.mp alive).1,?_⟩
  intro alive
  obtain ⟨v,found⟩ := (live_iff.mp alive).2
  exact ⟨v,found,fit v found⟩

theorem present_fit {h : Heap} {a : AccessPath} (ok : a.allocation.present h.shared) :
    Fits h a := by
  obtain ⟨v,found,bound⟩ := ok
  intro x e
  cases found.symm.trans e
  exact bound

theorem root_eq {w : Window} {h : Heap} (own : w.owns h.shared) :
    origin w.base = w.base := congrArg (fun n => {w.base with offset := n}) own.1.symm

def title (s : Slot) (route : Route) (w : Window) : AccessPath :=
  ⟨s,route,w,w.owner,[]⟩

theorem held {w : Window} {h : Heap} (own : w.owns h.shared) (s route) :
    (title s route w).current h ∧ w.present h.shared := by
  obtain ⟨t,mine,now⟩ := own.2.2.1
  obtain ⟨v,found,size⟩ := own.2.2.2
  simp only [AccessPath.current,title,root_eq own,now,mine,Window.present]
  exact ⟨trivial,v,found,by simp [own.1,size]⟩

theorem layout {h : Heap} {w : Window} (owner : Production.Authority.CanEnd h w) (s route) :
    Own.Source.Layout h (selected h (title s route w)) (title s route w) := by
  obtain ⟨t,mine,_⟩ := owner.1.2.2.1
  obtain ⟨v,found,size⟩ := owner.1.2.2.2
  refine ⟨fun _ => owner.1.1,fun _ => owner.1.2.1,fun _ => ⟨t,mine,mine⟩,?_,owner.2⟩
  intro _ x e
  rw [show (title s route w).allocation = w from rfl,root_eq owner.1] at e
  cases found.symm.trans e
  exact size

theorem expired {a : AccessPath} {h : Heap} (gone : ¬live h.shared a.allocation.base) :
    (selected h a).life (idOf a) = .dead ∧ Fits h a ∧ ∀ i n, ¬a.read h i n := by
  have absent : ∀ v, h.shared.objects.lookup (origin a.allocation.base) ≠ some v := by
    intro v found
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    exact gone ⟨(origin a.allocation.base,v),by rw [eq];simp,rfl,rfl⟩
  refine ⟨?_,fun v e => (absent v e).elim,fun _ _ ok => gone (Own.Source.read_live ok.2)⟩
  have miss : idOf a ∉ inventory h := fun m => by
    obtain ⟨v,e⟩ := (inventory_iff.mp m).2
    exact absent v e
  simp [selected,miss]

end Practical.Storage

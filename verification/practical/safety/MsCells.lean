import MsImage
import StorageSequence

namespace Practical.Memory.Cells
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Lifetime History History.SourcePlace.Calls.Replay
open Practical.Cleanup Program
set_option autoImplicit false

-- A base identifies actual storage, not the expression used to reach it.
-- Field and index numbers are resolved within the parent type. A leaf
-- update can select a different slot on each represented path.
abbrev Address := Ref × List Nat
abbrev Mask := Ref × List (Option Nat)
abbrev Store := Address → Option Handle
abbrev Values := Address → Option (List Handle)

def matchesPath : List (Option Nat) → List Nat → Bool
  | [],[] => true
  | m::ms,i::is => m.all (· == i) && matchesPath ms is
  | _,_ => false

def potential (p : Mask) (a : Address) := p.1 == a.1 && matchesPath p.2 a.2
def fixed (p : Mask) := p.2.all Option.isSome
def write (s : Store) (a : Address) (v : Handle) : Store :=
  fun x => if x == a then some v else s x

-- None means unknown, including an unmaterialized input. Weak updates
-- cannot turn an unknown previous value into an exact one.
def update (vs : Values) (p : Mask) (v : Handle) : Values := fun a =>
  if potential p a then
    if fixed p then some [v] else (vs a).map (v :: ·)
  else vs a

def models (vs : Values) (s : Store) :=
  ∀ a xs, vs a = some xs → ∃ w ∈ xs, s a = some w

variable {p : Mask} {a b : Address} {s : Store} {vs : Values} {v : Handle}

theorem samePath {ms x y} (single : List.all ms Option.isSome)
    (left : matchesPath ms x) (right : matchesPath ms y) : x = y := by
  induction ms generalizing x y with
  | nil => cases x <;> cases y <;> first | rfl | contradiction
  | cons m ms ih =>
    cases x with
    | nil => contradiction
    | cons a x =>
      cases y with
      | nil => contradiction
      | cons b y =>
        cases m with
        | none => contradiction
        | some n =>
          simp only [matchesPath,Option.all_some,Bool.and_eq_true,beq_iff_eq] at left right
          rw [left.1.symm.trans right.1,ih (Bool.and_eq_true_iff.mp single).2 left.2 right.2]

theorem single (known : fixed p) (l : potential p a) (r : potential p b) : a = b := by
  obtain ⟨x,u⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨y,w⟩ := Bool.and_eq_true_iff.mp r
  exact Prod.ext ((beq_iff_eq.mp x).symm.trans (beq_iff_eq.mp y)) (samePath known u w)

theorem sound (ok : models vs s) (actual : potential p a) :
    models (update vs p v) (write s a v) := by
  intro b xs found
  by_cases same : b = a
  · subst b
    refine ⟨v,?_,by simp [write]⟩
    simp only [update,actual,↓reduceIte] at found
    split at found
    · cases found; exact .head _
    · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
      exact .head _
  · simp only [write,beq_eq_false_iff_ne.mpr same,Bool.false_eq_true,↓reduceIte]
    by_cases hit : potential p b
    · have weak : ¬fixed p := fun certain => same (single certain hit actual)
      simp only [update,hit,↓reduceIte,weak] at found
      obtain ⟨old,before,rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨w,mem,value⟩ := ok _ _ before
      exact ⟨w,.tail _ mem,value⟩
    · exact ok _ _ (by simpa [update,hit] using found)

-- Existential placement in a *whole* returned value and universal
-- readability at any selected index are different tests.
def placed (s : Store) (region : Address → Prop) (v : Handle) :=
  ∃ a, region a ∧ s a = some v

theorem placement {region : Address → Prop}
    (hit : potential p a) (inside : ∀ x, potential p x → region x) :
    placed (write s a v) region v := ⟨a,inside _ hit,by simp [write]⟩

theorem unaffected {region : Address → Prop} {u : Handle}
    (kept : placed s region v) (hit : potential p a)
    (disjoint : ∀ x, region x → ¬potential p x) : placed (write s a u) region v := by
  obtain ⟨b,reg,val⟩ := kept
  have ne : b ≠ a := by rintro rfl; exact disjoint _ reg hit
  exact ⟨b,reg,by simp [write,ne,val]⟩

theorem overwritten {region : Address → Prop} {u : Handle}
    (unique : ∀ b, region b → s b = some v → b = a) (other : u ≠ v) :
    ¬placed (write s a u) region v := by
  rintro ⟨b,whereAt,hit⟩
  by_cases eq : b = a
  · simp [write,eq,other] at hit
  · exact eq (unique b whereAt (by simpa [write,eq] using hit))

structure Arm where
  heap : Heap
  address : Address
  values : Values

def permits (arm : Arm) (offset length : Nat) :=
  (arm.values arm.address).any fun options =>
    !options.isEmpty && options.all fun w =>
      Loans.available arm.heap (path (.local 0) w) && decide (offset + length ≤ w.window.size)

theorem everyRead {paths : List Arm} {arm : Arm} {i n}
    (each : paths.all (fun t => permits t i n)) (here : arm ∈ paths)
    (covered : models arm.values s) (binding : s arm.address = some v) :
    (path (.local 0) v).read arm.heap i n := by
  obtain ⟨options,known,ok⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp each arm here)
  obtain ⟨w,included,read⟩ := covered _ _ known
  cases binding.symm.trans read
  obtain ⟨ready,fit⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ included)
  exact (Practical.Storage.active_read (Loans.live.mp ready) (fun _ _ _ => false)).2 i n
    (of_decide_eq_true fit)

-- A saved approval cannot survive the release, relocation or transfer
-- of its selected backing. This applies also to a delayed read.
theorem invalidated {m : Flow.Machine} {locate : Resolve m} {q t : Flow.Config m}
    {log : List Row} {paths : List Arm} {arm : Arm} {i n}
    (run : Segment locate q log t) (fresh : Fresh q.1)
    (old : Practical.Storage.active q.1 (path (.local 0) v))
    (current : arm.heap = t.1) (here : arm ∈ paths)
    (covered : models arm.values s) (binding : s arm.address = some v)
    (changed : ¬History.preserved v.window.base log) :
    ¬paths.all (fun a => permits a i n) := by
  intro yes
  have read := everyRead yes here covered binding
  rw [current] at read
  obtain ⟨⟨_,_⟩,size⟩ := read.2
  exact changed ((Practical.Storage.Trace.captured run fresh old (readFits size).1
    (fun _ _ _ => false)).1.mp read)

end Practical.Memory.Cells

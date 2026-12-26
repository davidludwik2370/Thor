import P3GeneralPreservedBytes

/- The storage part of the ordinary zeroing reserve operation. The
   existing Flow relocation policy gives a changed allocation a fresh
   logical generation, even if its physical address is reused. The
   allocator's choice and its own effects stay external to this projection.
   Sizes below are bytes. The caller checks target representability. -/
namespace Production.Standard.General.Space
open PartC
set_option autoImplicit false

-- Do not conflate a default-initialized descriptor with allocated
-- storage at offset, generation and length zero.
def vacant : Value := ⟨"buffer",[],[]⟩

def Backed (h : Heap) (old : Option Window) (v : Value) : Prop :=
  match old with
  | none => v = vacant
  | some w => w.owns h.shared ∧ h.shared.objects.lookup w.base = some v

def apart (old : Option Window) (w : Window) : Prop :=
  ∀ block, old = some block → ¬sameAllocation w.base block.base

def Accessible (h : Heap) (old : Option Window) :=
  ∀ w, old = some w → freeOfLoans h.shared w.base

def Grantable (h : Heap) (key : Nat) :=
  Fresh h ∧ freeOfLoans h.shared ⟨key,h.next,0⟩

def replace (h : Heap) (old : Option Window) (key : Nat) (v : Value) : Window × Heap :=
  match old with
  | none => claim h key 0 v
  | some w => replaceBlock h w.base key 0 v

-- The success flag records whether the requested space is available.
-- No failed attempt is possible when existing capacity suffices. A
-- refusal when full does not change extent, bytes or ownership.
inductive Reserve (h : Heap) (old : Option Window) (v : Value) (need : Nat) :
    Bool → Heap → Option Window → Value → Prop where
  | enough (fit : need ≤ v.bits.length) : Reserve h old v need true h old v
  | refused (short : v.bits.length < need) : Reserve h old v need false h old v
  | grow (short : v.bits.length < need) (access : Accessible h old)
      (key : Nat) (fresh : Grantable h key) :
      Reserve h old v need true
        (replace h old key (extend v need)).2
        (some (replace h old key (extend v need)).1) (extend v need)

variable {h k : Heap} {old next : Option Window} {v out : Value} {need : Nat} {ok : Bool}

theorem refusal (action : Reserve h old v need false k next out) :
    v.bits.length < need ∧ k = h ∧ next = old ∧ out = v := by
  cases action with
  | refused lt => exact ⟨lt,rfl,rfl,rfl⟩

theorem available (action : Reserve h old v need true k next out) :
    out.bits.length = max v.bits.length need := by
  cases action with
  | enough le => exact (Nat.max_eq_left le).symm
  | grow lt =>
    have le := Nat.le_of_lt lt
    exact (extent le).trans (Nat.max_eq_right le).symm

theorem prefixKept (action : Reserve h old v need ok k next out) :
    Preserved v out v.bits.length := by
  cases action with
  | grow => exact grown _ _
  | _ => exact refl _ _

theorem freshAfter (action : Reserve h old v need ok k next out) (fresh : Fresh h) :
    Fresh k := by
  cases action with
  | grow _ _ key =>
    cases old with
    | none => exact (claimFresh fresh key 0 _).1
    | some w =>
      have less : Fresh (retire h w.base) :=
        fun x mem => fresh x (List.mem_filter.mp mem).1
      exact (claimFresh less key 0 _).1
  | _ => exact fresh

theorem newOwner {key : Nat} {img : Value} (good : Grantable h key) :
    let result := replace h old key img
    Authority.CanEnd result.2 result.1 ∧
    result.2.shared.objects.lookup result.1.base = some img := by
  cases old <;>
    exact ⟨⟨⟨rfl,rfl,⟨0,rfl,by simp [replace,replaceBlock,claim]⟩,
      ⟨img,by simp [replace,replaceBlock,claim],rfl⟩⟩,good.2⟩,
      by simp [replace,replaceBlock,claim]⟩

theorem preserved (entry : Backed h old v) (action : Reserve h old v need ok k next out) :
    Backed k next out ∧ (Accessible h old → Accessible k next) := by
  cases action with
  | grow _ _ key good =>
    have held := newOwner (old := old) (img := extend v need) good
    refine ⟨⟨held.1.1,held.2⟩,?_⟩
    intro _ w bound
    cases bound
    exact held.1.2
  | _ => exact ⟨entry,id⟩

-- Retained aliases belong to the old allocation, even at offsets
-- beyond the current length. A separate owner's aliases are handled
-- by the frame rule.
theorem expires {w : Window} (entry : Backed h (some w) v)
    (action : Reserve h (some w) v need true k next out)
    (growth : v.bits.length < need) (r : Ref) (same : sameAllocation w.base r) :
    ¬live k.shared r := by
  cases action with
  | enough fit => omega
  | grow _ access key good =>
    have own : Authority.CanEnd h w := ⟨entry.1,access w rfl⟩
    exact revokeAllViews good.1 (Authority.ownerLive own) same key 0 _

end Production.Standard.General.Space

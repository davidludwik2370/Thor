import P3GeneralPlaces

/- Logical length and physical size are different observations. A header
   can be copied without accessing its elements. Addresses are computed
   on mathematical integers before a memory instruction can be issued. -/
namespace Production.Standard.General
open PartC Calls
set_option autoImplicit false

-- A live header may cover only a prefix of a backing allocation. Its
-- logical extent is explicit even for a zero-width element type.
structure Sequence where
  backing : Window
  count : Nat
  stride : Nat

namespace Sequence
def Fits (a : Sequence) := a.count * a.stride ≤ a.backing.size

def cut (a : Sequence) (lo hi : Int) : Option Sequence :=
  if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (a.count : Int) then
    let n := (hi - lo).toNat
    (a.backing.project (lo.toNat * a.stride) (n * a.stride) a.backing.mutable).map
      fun w => ⟨w,n,a.stride⟩
  else none

def select (a : Sequence) (form : Subscript) (args : List Int) : Option Sequence :=
  match form,args with
  | .item,[i] => let first := position a.count i; a.cut first (first+1)
  | .range true true,[i,j] => a.cut (position a.count i) (position a.count j)
  | .range true false,[i] => a.cut (position a.count i) a.count
  | .range false true,[j] => a.cut 0 (position a.count j)
  | .range false false,[] => a.cut 0 a.count
  | _,_ => none

def checked (a : Sequence) (native : Bool) (form : Subscript) (args : List Int) :=
  if native && args.any (· < 0) then none else a.select form args

variable {a b : Sequence} {i j : Int}

theorem cutExact : a.cut i j = some b ↔
    0 ≤ i ∧ i ≤ j ∧ j ≤ (a.count : Int) ∧
    a.backing.project (i.toNat * a.stride) ((j-i).toNat * a.stride) a.backing.mutable =
      some b.backing ∧ b.count = (j-i).toNat ∧ b.stride = a.stride := by
  unfold cut
  split
  · rename_i h
    cases b with
    | mk win length stride =>
      simp [h.1,h.2.1,h.2.2,Option.map_eq_some_iff,eq_comm (a := length),eq_comm (a := stride)]
      constructor
      · rintro ⟨_,proj,rfl,len,width⟩
        exact ⟨proj,len,width⟩
      · rintro ⟨proj,len,width⟩
        exact ⟨_,proj,rfl,len,width⟩
  · rename_i h
    constructor
    · simp
    · exact fun r => (h ⟨r.1,r.2.1,r.2.2.1⟩).elim

theorem interval (ok : a.Fits) : (a.cut i j).isSome ↔
    0 ≤ i ∧ i ≤ j ∧ j ≤ (a.count : Int) := by
  constructor
  · intro h
    obtain ⟨v,p⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨lo,order,hi,_⟩ := cutExact.mp p
    exact ⟨lo,order,hi⟩
  · rintro ⟨lo,order,hi⟩
    have fits : i.toNat * a.stride + (j-i).toNat * a.stride ≤ a.backing.size := by
      rw [← Nat.add_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show i.toNat + (j-i).toNat ≤ a.count by omega)) ok
    simp [cut,lo,order,hi,Window.project,fits]

-- Every nonempty selected element has the source generation, grants
-- no ownership and retains exactly its original write permission.
theorem borrowed (hit : a.cut i j = some b) :
    sameAllocation b.backing.base a.backing.base ∧ b.backing.owner = none ∧
    b.backing.mutable = a.backing.mutable ∧
    b.backing.base.offset = a.backing.base.offset + i.toNat * a.stride ∧
    b.backing.size = b.count * a.stride ∧ b.Fits ∧
    b.backing.base.offset + b.backing.size ≤ a.backing.base.offset + a.backing.size := by
  obtain ⟨_,_,_,project,n,stride⟩ := cutExact.mp hit
  obtain ⟨same,own,_,_,within⟩ := cannotAmplify project
  unfold Window.project at project
  split at project
  · refine ⟨same,own,?_,?_,?_,?_,within⟩
    · rw [← Option.some.inj project]
    · rw [← Option.some.inj project]
    · rw [← Option.some.inj project,n]
    · unfold Fits
      rw [← Option.some.inj project,n,stride]
      exact Nat.le_refl _
  · contradiction

theorem afterMove {h : Heap} (fresh : Fresh h) (present : live h.shared a.backing.base)
    (hit : a.cut i j = some b) (slot ticket v) :
    ¬live (replaceBlock h a.backing.base slot ticket v).2.shared b.backing.base := by
  obtain ⟨⟨same,gen⟩,_⟩ := borrowed hit
  exact revokeAllViews fresh present ⟨same.symm,gen.symm⟩ slot ticket v

theorem element (ok : a.Fits) (native : Bool) (k : Int) :
    (a.checked native .item [k]).isSome ↔
    (if native then 0 else -(a.count : Int)) ≤ k ∧ k < (a.count : Int) := by
  by_cases sign : k < 0 <;> cases native <;>
    simp [checked,select,interval ok,position,sign] <;> omega

-- Agreement with the existing reader over its full representation,
-- including missing endpoints, out-of-bounds requests and wrong arity.
def integers (w : Window) : Sequence := ⟨w,w.size / 8,8⟩

theorem intFits (w : Window) : (integers w).Fits :=
  Nat.div_mul_le_self _ _

theorem intCut (w : Window) (lo hi : Int) :
    ((integers w).cut lo hi).map Sequence.backing = segment w lo hi := by
  let cell := w.project (lo.toNat * 8) ((hi-lo).toNat * 8) w.mutable
  let valid := 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (w.size / 8 : Nat)
  change (if valid then cell.map (fun v => Sequence.mk v (hi-lo).toNat 8) else none).map
    Sequence.backing = (if valid then cell else none)
  split
  · cases cell <;> rfl
  · rfl

theorem intAgreement (w : Window) (native : Bool) (form : Subscript) (args : List Int) :
    ((integers w).checked native form args).map Sequence.backing =
    checkedWindow native w form args := by
  unfold checked checkedWindow
  split
  · rfl
  unfold select selectWindow
  cases form with
  | item =>
    match args with
    | [] | _::_::_ => rfl
    | [_] => exact intCut _ _ _
  | range l h =>
    cases l <;> cases h <;>
      match args with
      | [] | [_] | [_,_] | _::_::_::_ => first | rfl | exact intCut _ _ _

end Sequence
end Production.Standard.General

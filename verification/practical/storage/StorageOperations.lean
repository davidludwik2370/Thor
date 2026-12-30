import StorageTyped
import ExprRepeat

namespace Practical.Storage.Operations
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard Production.Standard.General.Spec
set_option autoImplicit false

-- The runtime guard uses division before multiplication, with an
-- explicit zero-width case. A count can exceed the storage bound when
-- it produces no bytes. Negative counts remain invalid even then.
theorem repeat_check (len limit : Nat) (n : Int) :
    ThorValues.allowed true limit len n ↔
      0 ≤ n ∧ (scaled len n.toNat limit).isSome := by
  rw [ThorValues.size_guard]
  simp only [ThorValues.allowed,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,scaled]
  split <;> simp_all

theorem repetition {n s count k out} (legal : Operators.repetition n s count k = some out)
    (slots : Nat) (fits : k.toNat < 2^slots) :
    ThorValues.allowed true Constants.limit s.bytes.length k ∧
    scaled s.bytes.length k.toNat Constants.limit = some out.bytes.length ∧
    Practical.Expr.emit slots k.toNat s.bytes [] = out.bytes := by
  obtain ⟨emitted,_,size,ok⟩ := Practical.Expr.delivery legal slots fits
  have found := scaled_exact.mpr ⟨size,ok⟩
  exact ⟨(repeat_check ..).mpr ⟨(Practical.Expr.result legal).1,by rw [found];rfl⟩,found,emitted⟩

-- Saved places and values are paired in source order. A skipped
-- destination supplies no store. A selected overlapping write is still
-- observable through the alias of a skipped place.
structure Write where
  whereTo : RegionView
  permission : Standard.General.Authority
  offset : Nat
  width : Nat
  rhs : Value

def apply (h : Heap) (w : Write) : Option Heap :=
  if Typed.ready h w.whereTo && (w.permission w.whereTo.path.path).isNone &&
      decide (w.offset + w.rhs.bits.length ≤ w.whereTo.used) then
    writeWindow w.width h w.whereTo.path.allocation w.offset w.rhs
  else none

def assign (h : Heap) : List (Option Write) → Option Heap
  | [] => some h
  | none::ws => assign h ws
  | some w::ws => (apply h w).bind fun k => assign k ws

theorem wrote {h k : Heap} {w : Write} (pass : apply h w = some k) :
    w.whereTo.path.write w.permission h w.offset w.rhs.bits.length ∧
    ∃ before, Stored h k (origin w.whereTo.path.allocation.base)
      (w.whereTo.path.allocation.base.offset+w.offset) w.width w.rhs before := by
  unfold apply at pass
  split at pass
  · rename_i ok
    simp only [Bool.and_eq_true,Option.isNone_iff_eq_none,decide_eq_true_eq] at ok
    obtain ⟨can,done⟩ := write_exact pass
    exact ⟨(store_checked (Typed.ready_iff.mp ok.1.1) ok.1.2 can
      (rhs := w.rhs) ok.2 w.width).1,done⟩
  · contradiction

theorem old_places {h k ws} (pass : assign h ws = some k) (a : AccessPath) :
    (active k a ↔ active h a) ∧
    (selected k a).life (idOf a) = (selected h a).life (idOf a) ∧
    (Production.Authority.CanEnd k a.allocation ↔ Production.Authority.CanEnd h a.allocation) := by
  induction ws generalizing h with
  | nil => cases pass; simp
  | cons head tail ih =>
    cases head with
    | none => exact ih pass
    | some w =>
      obtain ⟨mid,step,rest⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨_,store⟩ := (wrote step).2
      obtain ⟨live,state,title⟩ := retained store a
      obtain ⟨live',state',title'⟩ := ih rest
      exact ⟨live'.trans live,state'.trans state,title'.trans title⟩

def updateByte (r : Ref) (i : Nat) (old : Option Nat) : Option Write → Option Nat
  | none => old
  | some w =>
    let base := w.whereTo.path.allocation.base
    let j := base.offset+w.offset
    if r = origin base ∧ j ≤ i ∧ i < j+w.rhs.bits.length then w.rhs.bits[i-j]? else old

theorem last_writer {h k ws} (pass : assign h ws = some k) (r : Ref) (i : Nat) :
    (k.shared.objects.lookup r).bind (fun v => v.bits[i]?) =
      ws.foldl (updateByte r i) ((h.shared.objects.lookup r).bind fun v => v.bits[i]?) := by
  induction ws generalizing h with
  | nil => cases pass;rfl
  | cons head tail ih =>
    cases head with
    | none => exact ih pass
    | some w =>
      obtain ⟨mid,step,rest⟩ := Option.bind_eq_some_iff.mp pass
      obtain ⟨v,store⟩ := (wrote step).2
      rw [ih rest,List.foldl_cons]
      congr 1
      by_cases eq : r = origin w.whereTo.path.allocation.base
      · subst r
        have hit := store.lookup (origin w.whereTo.path.allocation.base)
        rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hit
        rw [hit,store.found]
        simpa [updateByte] using byte_effect store hit (j := i)
      · simp [store.lookup,updateByte,eq]

end Practical.Storage.Operations

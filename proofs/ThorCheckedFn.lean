import VetFn
import ThorStatic
import ThorOwnerInput

/- Connect two separate facts. The checked fn obligation is over the actual
   argument's backing and bounds at entry. The storage theorem follows the
   same argument through the target scratch allocator and back to its caller.
   No second choice of program, initial extent, or flags is a premise. -/
namespace ThorCheckedFn
open ThorLifetime ThorLive

def extent (h : Heap) : VetAccess.Extent :=
  fun i => ((h i).map (fun b => b.data.length)).getD 0

-- A zero-length result carries no nonempty allocation obligation in
-- VetFn. Logical header identity is still checked by the storage model.
def obligation (xs : List Int) : VetFn.Body :=
  .use (.input 0) false (if xs.isEmpty then .scalar else .alloc (.give (.owned 0)))

theorem caller {s h v xs} (space : Above s h) (input : payload h (borrow v) = some xs) :
    ∃ c : VetFn.Caller, c.initial = extent h ∧ c.high = s.next ∧
      c.arg 0 = ⟨v.ticket,v.base,v.size⟩ ∧ VetFn.Pre c c.initial 0 (obligation xs) := by
  simp [payload,borrow,guard,valid,Option.bind_eq_some_iff] at input
  obtain ⟨b,hb,fits,_⟩ := input
  have hb1 := of_decide_eq_true fits.1
  have hb2 := of_decide_eq_true fits.2
  have low : v.ticket < s.next := by
    apply Nat.lt_of_not_ge; intro bad
    rw [space _ bad] at hb
    contradiction
  let c : VetFn.Caller := {
    high := s.next, initial := extent h, arg := fun _ => ⟨v.ticket,v.base,v.size⟩
    fresh := fun i hi => by simp [extent,space i hi]
    valid := fun _ => ⟨low,by simp [VetAccess.Fits,extent,hb]; omega⟩ }
  refine ⟨c,rfl,rfl,rfl,VetFn.safe_for_all_callers _ ?_ c⟩
  unfold obligation
  split <;> decide

def SafeEdge (h : Heap) (s : Local) (slot a depth : Nat) : Prop :=
  ∃ v xs, s.slots.lookup slot = some v ∧ payload h (borrow v) = some xs ∧
    (∃ c : VetFn.Caller, c.initial = extent h ∧ c.high = s.next ∧
      c.arg 0 = ⟨v.ticket,v.base,v.size⟩ ∧ VetFn.Pre c c.initial 0 (obligation xs)) ∧
    ∀ r : Naming, ∃ ps, forwards a xs s.next depth = some ps ∧
      let post := install (image r h) (ps.map (translate r))
      (ref r v).ticket ≠ r.atTarget s.next ∧
      payload post (borrow (ref r v)) = some xs ∧
      payload post (ref r (whole s.next xs.length)) = some xs ∧
      put post (r.atTarget s.next,none) = image r h

theorem reached {pre post s h out dst src a depth}
    (done : run false id id (pre ++ Cmd.copy dst src a depth :: post) s h = some out) :
    ∃ t k, run false id id pre s h = some (t,k) ∧
      ∃ v xs, t.slots.lookup src = some v ∧ payload k (borrow v) = some xs := by
  induction pre generalizing s h with
  | nil =>
    refine ⟨s,h,rfl,?_⟩
    simp [run,prepare,Option.bind_eq_some_iff] at done
    grind
  | cons op pre ih =>
    simp only [List.cons_append,run,id_eq,List.map_id] at done ⊢
    cases eq : prepare false h s op with
    | none => simp [eq] at done
    | some p =>
      obtain ⟨q,ps⟩ := p
      simp [eq,guard] at done ⊢
      split at done
      · simpa [*] using ih done
      · contradiction

theorem same_input {src dst hints} (ok : ThorOwnerInput.accepts src dst hints = true) :
    ∃ plan out, ThorOwnerParse.read src = some plan ∧
      ThorOwnerInput.render src hints plan = some dst ∧
      let ops := ThorOwnerParse.commands plan
      (∀ flags r, finish true (observe r) (translate r)
        ((ThorStatic.native flags (ops.map ThorStatic.required)).map Prod.snd) = some (out,blank)) ∧
      ∀ pre post dest slot a depth, ops = pre ++ Cmd.copy dest slot a depth :: post →
        ∃ s h, run false id id pre {} blank = some (s,h) ∧ SafeEdge h s slot a depth := by
  obtain ⟨plan,out,read,render,done,target⟩ := ThorOwnerInput.checked ok
  refine ⟨plan,out,read,render,?_,?_⟩
  · intro flags r
    rw [ThorStatic.required_steps]
    exact target r
  · intro pre post dest slot a depth eq
    rw [ThorUnwind.deferred,finish,eq] at done
    obtain ⟨_,body,_⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨s,h,arrived,v,xs,lookup,pay⟩ := reached body
    have space := frontier (show Above {} blank from fun _ _ => rfl) arrived
    exact ⟨s,h,arrived,v,xs,lookup,pay,caller space pay,
      fun r => roundtrip h v r a s.next depth xs (space _ (Nat.le_refl _)) pay⟩

theorem singleton {c f o h hints}
    (ok : ThorOwnerInput.packageCheck c [f] [o] [h] [] hints = true) :
    ThorOwnerInput.accepts f.raw o.raw (hints h) = true := by
  simp only [ThorOwnerInput.packageCheck,Bool.and_eq_true] at ok
  exact ok.2

end ThorCheckedFn

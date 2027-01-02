import HSelection

namespace Practical.Hardening.CallFrame
open Practical.Hardening Practical.Hardening.Storage Practical.Hardening.Summary
open Practical.Hardening.Execution
set_option autoImplicit false

-- One direct call inside a wrapper. Arguments have already been arranged in
-- parameter order. Result cells 0..arity-1 are reserved by the caller. A
-- scalar result has no header. The continuation includes cleanup in run order.
structure Frame where
  before : List Op
  actual : Nat → Nat
  expects : List Bool
  after : List Action
  output : Slots
  shape : List Bool

structure Packet where
  heap : State
  values : Slots

def Good (s : State) (r : Packet) :=
  protects s.next s r.heap ∧ Returns.Exact s.next r.heap r.values

def localState (f : Frame) (s : State) := run s f.before

def enter (f : Frame) (s : State) : State :=
  let t := localState f s
  {t with slot := t.slot ∘ f.actual}

theorem actualRead (f : Frame) (s : State) (i : Nat) :
    allowed (enter f s).next (enter f s) (.use (.inspect i)) =
      (localState f s).live ((localState f s).slot (f.actual i)) := by
  simp [allowed,enter,mutates,operand]

theorem entry {f : Frame} {s : State} (ok : Valid s) (front : scan s.next s f.before) :
    Safe s.next s f.before ∧ protects s.next s (enter f s) := by
  obtain ⟨le,⟨bound,live⟩,same⟩ := frame (Nat.le_refl _) ok front
  exact ⟨safePrefix front,le,⟨fun i => bound (f.actual i),live⟩,same⟩

-- Preserve the caller's old cells, never the callee's private slot map.
def resume (f : Frame) (s : State) (r : Packet) : State :=
  {r.heap with slot := fun i => (r.values[i]?.join).getD ((localState f s).slot i)}

theorem position {r : Packet} {i o : Nat} (atIndex : r.values[i]? = some (some o))
    (f : Frame) (s : State) : (resume f s r).slot i = o := by simp [resume,atIndex]

theorem untouched {r : Packet} {i : Nat} (empty : r.values[i]?.join = none)
    (f : Frame) (s : State) :
    (resume f s r).slot i = (localState f s).slot i := by simp [resume,empty]

theorem restored {f : Frame} {s : State} {r : Packet} (ok : Valid s)
    (front : scan s.next s f.before) (got : Good (enter f s) r) :
    protects s.next s (resume f s r) := by
  have locals := frame (Nat.le_refl _) ok front
  have same := trans locals (show protects s.next (localState f s) r.heap from
    ⟨got.1.1,got.1.2.1,fun o h => got.1.2.2 o (Nat.lt_of_lt_of_le h locals.1)⟩)
  refine ⟨same.1,⟨?_,same.2.1.2⟩,same.2.2⟩
  intro i
  have old := Nat.lt_of_lt_of_le (locals.2.1.1 i) got.1.1
  cases h : r.values[i]? with
  | none => simp [resume,h,localState]; exact old
  | some v =>
    cases v with
    | none => simp [resume,h,localState]; exact old
    | some o =>
      rw [position h]
      exact got.1.2.1.2 o ((got.2.2 o).mp
        (List.mem_filterMap.mpr ⟨some o,List.mem_of_getElem? h,rfl⟩)).2

def finish (f : Frame) (s : State) (r : Packet) : Packet :=
  let last := f.after.foldl step (resume f s r)
  ⟨last,Returns.snapshot last f.output⟩

def accepts (f : Frame) (s : State) (r : Packet) : Bool :=
  let out := finish f s r
  r.values.map Option.isSome == f.expects && scan s.next (resume f s r) (f.after.map Op.use) &&
    valid s.next f.shape out.values && (owners out.values).all out.heap.live &&
    Returns.covered s.next out.heap out.values

-- Every returned generation is discharged exactly once. Death is measured
-- from the actual transitions, so a replacement cannot pay by forwarding
-- its successor under the same header.
def Accounted (f : Frame) (s : State) (r : Packet) :=
  let closed := retiredBy (resume f s r) f.after
  let out := finish f s r
  closed.Nodup ∧ (owners out.values).Nodup ∧
    ∀ o ∈ owners r.values, (o ∈ closed ↔ o ∉ owners out.values)

theorem discharge {f : Frame} {s : State} {r : Packet} (le : s.next ≤ (enter f s).next) (back : protects s.next s (resume f s r))
    (got : Good (enter f s) r) (pass : scan s.next (resume f s r) (f.after.map Op.use))
    (post : Good s (finish f s r)) : Accounted f s r := by
  refine ⟨(retirements back.2.1 back.1 pass).1,post.2.1,?_⟩
  intro o returned
  have live : (resume f s r).live o := ((got.2.2 o).mp returned).2
  have lower := Nat.le_trans le ((got.2.2 o).mp returned).1
  rw [death (back.2.1.2 o live) live,post.2.2]
  simp [finish,lower]

theorem composed {f : Frame} {s : State} {r : Packet} (ok : Valid s)
    (front : scan s.next s f.before) (got : Good (enter f s) r)
    (yes : accepts f s r) :
    r.values.map Option.isSome = f.expects ∧ Safe s.next (resume f s r) (f.after.map Op.use) ∧
    Good s (finish f s r) ∧ (finish f s r).values.map Option.isSome = f.shape ∧
    Accounted f s r := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨⟨⟨⟨expected,pass⟩,layout⟩,live⟩,all⟩ := yes
  have back := restored ok front got
  have tail := frame back.1 back.2.1 pass
  rw [actionRun] at tail
  have kept : protects s.next s (finish f s r).heap := trans back tail
  have post : Good s (finish f s r) :=
    ⟨kept,Returns.survivors kept.2.1 layout live all⟩
  have shape := layout
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at shape
  exact ⟨expected,safePrefix pass,post,shape.1.1,discharge (entry ok front).2.1 back got pass post⟩

end Practical.Hardening.CallFrame

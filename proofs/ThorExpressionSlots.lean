import ThorExpressionLocal

/- Checked destination conversion. The earlier declaration theorem takes
   one total runtime. Prove that the two independent conversions produce
   that same runtime and that a successful check needs no fallback. -/
namespace ThorExpressionSlots
open ThorExpressions
open ThorExpressionOps (Word)
open ThorFrontInfer (Ty)
open ThorLocalTyping (intLiteral Slot)
open ThorLocalEmission (Values Runtime)

def convert (b : Bool) (w : Word) (t : Ty) (v : Value) : Option Value := do
  if v.ty == t then return v
  if v.ty == .atom "string" true && t == .atom "string" false then return ⟨t,v.cells⟩
  let [n] := v.cells | none
  guard (v.ty == intLiteral)
  if let some fmt := ThorScalarOps.format t then
    let x := ThorValues.convert b fmt (n < 0) n.natAbs 0
    return ⟨t,[ThorExpressionOps.bits fmt x]⟩
  return ⟨t,[← ThorScalarOps.coerce b w intLiteral t n]⟩

theorem agreement (w t v) : convert true w t v = convert false w t v := by
  simp only [convert,ThorValues.conversion,ThorScalarOps.coercion]

theorem unchanged {b w t v} (h : v.ty = t) : convert b w t v = some v := by
  simp [convert,h]

theorem checkedInteger {b w t m n} (known : ThorScalarOps.width w t = some m)
    (dst : t ≠ intLiteral) (integer : ThorScalarOps.format t = none) :
    convert b w t ⟨intLiteral,[n]⟩ =
      if ThorScalarOps.inside m.machine n then some ⟨t,[n]⟩ else none := by
  have ne := Ne.symm dst
  cases b <;> try rw [agreement]
  all_goals
    by_cases h : ThorScalarOps.inside m.machine n <;>
      simp [convert,ne,integer,guard,ThorScalarOps.coerce,known,ThorScalarOps.contextual,h] <;>
      simp [intLiteral]

def checked (b : Bool) (w : Word) : List Slot → Pack → Option Pack
  | [],[] => some []
  | s::ss,x::xs => do
    let v ← convert b w s.2 x
    return v :: (← checked b w ss xs)
  | _,_ => none

theorem sameCheck (w ss vs) : checked true w ss vs = checked false w ss vs := by
  induction ss generalizing vs with
  | nil => cases vs <;> rfl
  | cons s ss ih => cases vs <;> simp only [checked,agreement,ih]

def values (b : Bool) (w : Word) (zero : Ty → Value) : Values Value :=
  ⟨zero,fun t v => (convert b w t v).getD v⟩

theorem noFallback {w ss xs vs} (h : checked false w ss xs = some vs) (zero b) :
    (ss.zip xs).map (fun p => (values b w zero).coerce p.1.2 p.2) = vs ∧
    ss.length = xs.length := by
  have agree : checked b w ss xs = some vs := by cases b; exact h; rw [sameCheck,h]
  clear h
  induction ss generalizing xs vs with
    | nil => cases xs <;> simp [checked] at agree; subst vs; exact ⟨rfl,rfl⟩
    | cons s ss ih =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        simp [checked,Option.bind_eq_some_iff] at agree
        obtain ⟨v,hv,ys,hy,rfl⟩ := agree
        simp [values,hv,(ih hy).2]
        exact (ih hy).1

theorem sameRuntime (w zero) : values true w zero = values false w zero := by
  unfold values
  simp only [agreement]

def runtime {W A : Type} (b : Bool) (w : Word) (zero : Ty → Value)
    (ambient : W → A) (capture : ThorLocalTyping.Id → W → Option A) : Runtime W Value A :=
  ⟨values b w zero,ambient,capture⟩

open ThorComposition
theorem effects {W C A : Type} {d i f it o out cleanup cs}
    (h : Composed (W := W) (V := Value) (C := C) d i f it o out cleanup cs)
    (word zero) (ambient : W → A) (capture state pending) :
    ∃ effect,
      ThorLocalEmission.sourceRun (runtime false word zero ambient capture)
        (ThorLocalTyping.parts it.tree) o.slots cleanup f.source state pending = some effect ∧
      run (runtime true word zero ambient capture) out o f cs state pending = some effect := by
  simp only [runtime,sameRuntime]
  exact h.effects A _ state pending



-- Reject an incompatible destination instead of using the total
-- declaration runtime's fallback. Keep every value of the pack, including
-- positions subsequently consumed by blanks. A missing initializer has
-- its own zero-initialization rule and does not attempt a conversion.
def prepare {W : Type} (b : Bool) (word : Word) (empty : Bool)
    (slots : List Slot) : Out W → Option (Out W)
  | .leave k w => some (.leave k w)
  | .diverge w => some (.diverge w)
  | .ok w xs =>
    if empty then some (.ok w xs)
    else (checked b word slots xs).map (.ok w)

theorem prepared {W C : Type} {d i f it o out cleanup cs}
    (h : Composed (W := W) (V := Value) (C := C) d i f it o out cleanup cs)
    (word w) :
    prepare true word cs.isEmpty o.slots (stack f cs w []) =
      prepare false word (ThorLocalTyping.parts it.tree).initializers.isEmpty o.slots
        (ThorLocalEmission.evaluate f.source (ThorLocalTyping.parts it.tree).initializers w) := by
  rw [executes h.linked,ThorLocalEmission.exactEffects (f := f.source) (fun _ _ _ => rfl)]
  have empty : cs.isEmpty = (ThorLocalTyping.parts it.tree).initializers.isEmpty := by
    have rows := h.linked
    generalize (ThorLocalTyping.parts it.tree).initializers = es at rows ⊢
    cases rows <;> rfl
  rw [empty]
  cases ThorLocalEmission.evaluate f.source (ThorLocalTyping.parts it.tree).initializers w <;>
    simp only [prepare,sameCheck]

end ThorExpressionSlots

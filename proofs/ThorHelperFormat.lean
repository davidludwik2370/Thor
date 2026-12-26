import ThorHelperText

/- A field's capture operation is chosen by the resolved operand type.
   Ordinary references stay shallow. Borrowed big numbers use a snapshot.
   User renderers may observe and change the world. -/
namespace ThorHelperFormat
open ThorHelperText ThorHelperEffects
variable {W A V : Type}

structure Hole (W A V : Type) where
  value : Act W A
  capture : A → Act W V
  width : Act W Int
  limit : Nat
  invalid : Nat
  render : V → Act W Field
  flags : Flags
  release : V → W → W

inductive Part (W A V : Type) where
  | literal (text : Text)
  | field (expr : Hole W A V)

def spec : Part W A V → Act W Text
  | .literal t,w => .ok w t
  | .field f,w => bind (f.value w) fun a u =>
    bind (f.capture a u) fun v s => close (f.release v) <|
      bind (f.width s) fun n t =>
      if 0 ≤ n ∧ n ≤ (f.limit : Int) then
        bind (f.render v t) fun pieces y => .ok y (layout f.flags n.toNat pieces)
      else .leave (failureCode f.invalid) t

-- The first two operations write a saved register. A failed save does
-- not install a cleanup. The width guard precedes native conversion.
inductive Instr (W V : Type) where
  | append (text : Text)
  | call (save : Act W V) (width : Act W Int) (limit err : Nat)
         (render : V → Act W Field) (flags : Flags) (drop : V → W → W)

def emit : Part W A V → Instr W V
  | .literal t => .append t
  | .field f => .call (fun w => bind (f.value w) f.capture) f.width f.limit f.invalid
                       f.render f.flags f.release

def run : Instr W V → Act W Text
  | .append t,w => .ok w t
  | .call save width limit err render flags release,w =>
    bind (save w) fun reg s => close (release reg) <|
      match width s with
      | .ok t n =>
        if n < 0 ∨ n.toNat > limit then .leave (failureCode err) t
        else bind (render reg t) fun pieces y => .ok y (write flags n.toNat pieces)
      | .leave k t => .leave k t
      | .diverge t => .diverge t

theorem instruction (p : Part W A V) : run (emit p) = spec p := by
  funext w
  cases p with
  | literal => rfl
  | field f =>
    simp only [emit,run,spec,chain,aligned]
    congr 1
    funext a u
    congr 1
    funext v s
    cases f.width s with
    | ok t n =>
      simp only [ThorHelperEffects.bind]
      have h : (n < 0 ∨ n.toNat > f.limit) ↔ ¬ (0 ≤ n ∧ n ≤ (f.limit : Int)) := by omega
      simp only [h,ite_not]
    | _ => rfl

theorem interpolation (parts : List (Part W A V)) (w) :
    push ((parts.map emit).map run) [] w = join (parts.map spec) w :=
  compiled spec run emit instruction parts w

theorem captured (f : Hole W A V) {w u a s v t n}
    (h : f.value w = .ok u a) (c : f.capture a u = .ok s v)
    (d : f.width s = .ok t n) (ok : 0 ≤ n ∧ n ≤ (f.limit : Int)) :
    run (emit (.field f)) w = close (f.release v) (bind (f.render v t)
      (fun pieces y => .ok y (layout f.flags n.toNat pieces))) := by
  rw [instruction]
  simp [spec,h,ThorHelperEffects.bind,c,d,ok.1,ok.2]

end ThorHelperFormat

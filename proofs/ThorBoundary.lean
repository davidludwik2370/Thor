import ThorTranslation

/- Core 1. Programs at each boundary can have different representations.
   C is one fixed configuration and build history, I a call/context including
   its initial state, A the public interface, O a COMPLETE observation.
   A silent infinite execution must have an observation too. An empty
   relation cannot stand for divergence. The intended interpretations of
   these parameters are separate obligations, see translation-boundary.md. -/
namespace ThorBoundary

structure Meaning (P C I A O : Type) where
  valid : C → P → Prop
  api : C → P → A
  permits : C → P → I → Prop
  observes : C → P → I → O → Prop

variable {S T U C I A O : Type}
variable {src : Meaning S C I A O} {dst : Meaning T C I A O}
  {out : Meaning U C I A O} {c : C} {s : S} {t : T} {u : U}

-- Validity and permitted inputs are set by the source, before lowering.
-- Target nondeterminism may resolve choices but cannot add a behavior.
structure Refines (src : Meaning S C I A O) (dst : Meaning T C I A O)
    (c : C) (s : S) (t : T) : Prop where
  valid : dst.valid c t
  interface_eq : dst.api c t = src.api c s
  accepts : ∀ i, src.permits c s i → dst.permits c t i
  progress : ∀ i, src.permits c s i → ∃ o, dst.observes c t i o
  allowed : ∀ i, src.permits c s i → ∀ o, dst.observes c t i o → src.observes c s i o

theorem trans (a : Refines src dst c s t) (b : Refines dst out c t u) :
    Refines src out c s u where
  valid := b.valid
  interface_eq := b.interface_eq.trans a.interface_eq
  accepts i h := b.accepts i (a.accepts i h)
  progress i h := b.progress i (a.accepts i h)
  allowed i h o x := a.allowed i h o (b.allowed i (a.accepts i h) o x)

theorem deterministic (r : Refines src dst c s t) {i : I} {expected : O}
    (ok : src.permits c s i) (only : ∀ o, src.observes c s i o → o = expected) :
    ∀ o, dst.observes c t i o ↔ o = expected := by
  intro o
  constructor
  · exact fun h => only o (r.allowed i ok o h)
  · intro eq
    obtain ⟨actual, run⟩ := r.progress i ok
    rwa [eq, ← only actual (r.allowed i ok actual run)]

-- A complete translation includes availability. A partial checker has
-- no such implication. In a native interpretation every build choice
-- must be covered, including failure or nontermination (none).
def Correct (src : Meaning S C I A O) (dst : Meaning T C I A O)
    (translate : C → S → Option T) : Prop :=
  ∀ c s, src.valid c s → ∃ t, translate c s = some t ∧ Refines src dst c s t

-- Mandatory rejection is a separate source judgment. The same build must
-- have no runnable image and issue an appropriate diagnostic. Failure alone
-- (for instance an internal error or timeout) cannot discharge it.
def Rejects {Diagnostic : Type} (invalid : C → S → Prop)
    (appropriate : C → S → Diagnostic → Prop)
    (build : C → S → Option T × List Diagnostic) : Prop :=
  ∀ c s, invalid c s → (build c s).1 = none ∧
    ∃ d ∈ (build c s).2, appropriate c s d

theorem compose {f : C → S → Option T} {g : C → T → Option U}
    (left : Correct src dst f) (right : Correct dst out g) :
    Correct src out (fun c s => (f c s).bind (g c)) := by
  intro c s h
  obtain ⟨t, ht, a⟩ := left c s h
  obtain ⟨u, hu, b⟩ := right c t a.valid
  exact ⟨u, by simp [ht, hu], trans a b⟩

inductive Verdict where
  | verified | unsupported | incorrect
  deriving DecidableEq

variable {Evidence : Type}

-- Quantify over arbitrary evidence, even if produced by a faulty emitter.
def Sound (src : Meaning S C I A O) (dst : Meaning T C I A O)
    (check : C → S → T → Evidence → Verdict) : Prop :=
  ∀ c s t e, src.valid c s → check c s t e = .verified → Refines src dst c s t

-- Neither the presence of a certificate nor an existentially good
-- candidate suffices. Tie every witness to the actual translation.
theorem viaCheck {check : C → S → T → Evidence → Verdict}
    {translate : C → S → Option T} (sound : Sound src dst check)
    (covered : ∀ c s, src.valid c s →
      ∃ t e, translate c s = some t ∧ check c s t e = .verified) :
    Correct src dst translate := by
  intro c s h
  obtain ⟨t, e, emitted, verified⟩ := covered c s h
  exact ⟨t, emitted, sound c s t e h verified⟩

-- Worked instance. All six ThorTranslation constructors, arbitrary operand
-- actions and initial worlds. This is exactly the existing action model,
-- including every Stop and the post-state. A limit is a model observation,
-- never evidence of native divergence or a successful native run.
namespace Fragment
open ThorTranslation ThorSemantics

def meaning {P : Type} (run : Inputs → P → Action Result) :
    Meaning P Unit (Inputs × World) Unit (Except Stop Result × World) where
  valid := fun _ _ => True
  api := fun _ _ => ()
  permits := fun _ _ _ => True
  observes := fun _ p i o => run i.1 p i.2 = o

def verify (_ : Unit) (s : Source) (t : Target) (_ : Unit) : Verdict :=
  if accepts s t then .verified else .unsupported

theorem sound : Sound (meaning source) (meaning target) verify := by
  intro _ p t _ _ h
  have eq : lower p = t := by simpa [verify, accepts] using h
  subst t
  refine ⟨trivial, rfl, fun _ _ => trivial, fun _ _ => ⟨_, rfl⟩, ?_⟩
  intro i _ o h
  change target i.1 (lower p) i.2 = o at h
  rw [preserves] at h
  exact h

theorem total : Correct (meaning source) (meaning target) (fun _ p => some (lower p)) := by
  apply viaCheck sound
  intro _ p _
  exact ⟨lower p, (), rfl, by simp [verify, accepts]⟩

end Fragment
end ThorBoundary

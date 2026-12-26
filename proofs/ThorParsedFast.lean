import ThorScalarDriver

/- The native selector reads flags. A redundant object bit supplied in
   a model record cannot turn executable code into an exported library.
   Derive the effective mode, including on ill-paired flag combinations. -/
namespace ThorParsedFast
open ThorScalar (Bytes)
open ThorScalarDelivery (Request Fallback domain ordinary)
open ThorScalarDriver (recognize spell start)
set_option maxHeartbeats 2400000

def effective (r : Request) : Request := {r with object := r.flags.contains .object}
def noFallback : Fallback := fun _ _ => none

theorem flags {r : Request} {lib} (ok : recognize (r.flags.map spell) = some lib) :
    ordinary (effective r) ∧ lib = (effective r).object := by
  obtain ⟨a,b,c⟩ := ThorScalarDriver.decode r.flags
  simp only [recognize,a,b,c] at ok
  split at ok
  · next h =>
    cases ok
    simp only [Bool.and_eq_true_iff,beq_iff_eq] at h
    simp only [ordinary,effective,Bool.and_eq_true_iff,beq_iff_eq]
    exact ⟨⟨⟨h.1,trivial⟩,h.2.symm⟩,trivial⟩
  · contradiction

theorem exact {r src out} (yes : start noFallback r src = some out) :
    domain (effective r) src ∧ start noFallback (effective r) src = some out := by
  unfold start at yes
  split at yes
  · contradiction
  · next lib mode =>
    obtain ⟨a,b⟩ := flags mode
    subst lib
    split at yes
    · contradiction
    · next small =>
      split at yes
      · contradiction
      · next t executed =>
        rw [ThorScalarRust.compiled] at executed
        obtain ⟨f,valid,s,e⟩ := ThorScalarNative.recognized.mp executed
        rw [ThorScalarDelivery.delivered] at yes
        cases yes
        have good : domain (effective r) src := ⟨a,Nat.le_of_not_gt small,f,valid,s⟩
        refine ⟨good,?_⟩
        rw [ThorScalarDriver.dispatch good,← e]
        exact ThorScalarDelivery.path noFallback a good.2.1 valid s

theorem fallback {r src} (miss : start noFallback r src = none) (other) :
    start other r src = other r src := by
  simp only [start,ThorScalarDelivery.delivered] at *
  split
  · rfl
  · next lib he =>
    rw [he] at miss
    split
    · rfl
    · next small =>
      simp only [small,ite_false] at miss
      cases x : ThorScalarRust.execute lib src with
      | none => rfl
      | some y => rw [x] at miss; contradiction

def Claim (r : Request) (src : Bytes) : Prop :=
  match start noFallback r src with
  | none => ¬domain (effective r) src ∧ ∀ other, start other r src = other r src
  | some dst => domain (effective r) src ∧ ∀ w, 32 ≤ w → ∀ World : Type,
    ThorBoundary.Refines (ThorScalarDelivery.source w World) (ThorScalarDelivery.target w World)
      (effective r) src dst

theorem decision (r src) : Claim r src := by
  unfold Claim
  cases h : start noFallback r src with
  | none =>
    refine ⟨fun valid => ?_,fallback h⟩
    obtain ⟨dst,ready,_⟩ := ThorScalarDriver.production (w:=32) (by decide) Unit noFallback _ _ valid
    have same : start noFallback r src = start noFallback (effective r) src := by
      simp only [start,ThorScalarDelivery.delivered,effective,noFallback]
    rw [h,ready] at same
    contradiction
  | some dst =>
    obtain ⟨valid,ready⟩ := exact h
    refine ⟨valid,?_⟩
    intro w width World
    obtain ⟨y,q,p⟩ := ThorScalarDriver.production width World noFallback _ _ valid
    rw [q] at ready
    cases ready
    exact p

end ThorParsedFast

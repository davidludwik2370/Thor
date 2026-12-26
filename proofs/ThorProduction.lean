import ThorExtension

/- Core 5. The consumer supplies *both* typed projections. Check an actual
   target including its ABI, not just the existence of a good translation.
   A codec must also account for the complete concrete artifact. Its grammar
   and interpretation are explicit, separate from the Core 8 parser obligation. -/
namespace ThorProduction
open ThorTyped ThorExtension

deriving instance DecidableEq for Flow.Instr

abbrev Target := Flow.Program Flow.Instr

def agrees (c : Config) (u : UnitCode) (t : Target) : Bool :=
  match build c u with
  | none => false
  | some actual => decide (actual.api = t.api ∧ actual.code = t.code)

theorem agrees_iff (c : Config) (u : UnitCode) (t : Target) :
    agrees c u t ↔ build c u = some t := by
  unfold agrees
  cases h : build c u with
  | none => simp
  | some v => cases v; cases t; simp

theorem refinement (c : Config) (u : UnitCode) (t : Target) (ok : agrees c u t) :
    accepted c u ∧ ThorBoundary.Refines meaning Flow.odin c u t := by
  have h := (agrees_iff c u t).mp ok
  have valid := coverage c u
  rw [h] at valid
  obtain ⟨v,hv,ref⟩ := correct c u valid.symm
  rw [h] at hv
  exact ⟨valid.symm,(Option.some.inj hv) ▸ ref⟩

-- The input side is never selected by the target or a cache hit. A codec
-- can check many independent units against one artifact (e.g. all calls).
structure Pair where
  src : UnitCode
  dst : Target

structure Plan (Artifact : Type) where
  cfg : Config
  image : Artifact
  regions : List Pair
  ready : Bool

inductive Verdict | verified | unsupported | incorrect
  deriving DecidableEq, Repr

variable {A : Type} [DecidableEq A]

def replay (p : Plan A) (actual : A) : Verdict :=
  if !p.ready || p.regions.isEmpty then .unsupported
  else if p.image = actual ∧ p.regions.all (fun r => agrees p.cfg r.src r.dst) then .verified
  else .incorrect

structure Evidence (p : Plan A) (actual : A) : Prop where
  supported : p.ready
  nonempty : p.regions ≠ []
  complete : p.image = actual
  each : ∀ r ∈ p.regions, build p.cfg r.src = some r.dst ∧ accepted p.cfg r.src ∧
    ThorBoundary.Refines meaning Flow.odin p.cfg r.src r.dst

theorem exactReplay (p : Plan A) (a : A) : replay p a = .verified ↔ Evidence p a := by
  constructor
  · intro h
    unfold replay at h
    split at h
    · contradiction
    rename_i gate
    split at h
    · rename_i all
      simp only [Bool.or_eq_true,Bool.not_eq_true',List.isEmpty_iff,not_or,
        Bool.not_eq_false] at gate
      refine ⟨gate.1,gate.2,all.1,fun r m => ?_⟩
      have same := List.all_eq_true.mp all.2 r m
      exact ⟨(agrees_iff ..).mp same,refinement _ _ _ same⟩
    contradiction
  · intro h
    have all : p.regions.all (fun r => agrees p.cfg r.src r.dst) := by
      exact List.all_eq_true.mpr fun r m => (agrees_iff ..).mpr (h.each r m).1
    simp [replay,h.supported,h.nonempty,h.complete,all]

-- This is also the cache policy. Consume the bytes that were delivered,
-- without a shortcut for a matching cache key or a historic certificate.
theorem unique_delivery (p : Plan A) {cold hit : A}
    (a : replay p cold = .verified) (b : replay p hit = .verified) : cold = hit :=
  ((exactReplay _ _).mp a).complete.symm.trans ((exactReplay _ _).mp b).complete

end ThorProduction

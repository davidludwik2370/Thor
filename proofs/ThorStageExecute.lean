import ThorStageMaterial

/- Helpers have two independent observation indices (calls, loops).
   Neither index is a timeout. Only an actual recorded resource event
   can interrupt an otherwise pending computation. -/
namespace ThorStageExecute
open ThorStageDemand
open ThorStageSnapshot
open ThorStageMaterial (Output emit)
open ThorInvokeHistory (History Stable Completes Settles Diverges)
open ThorCompositionPilot (World)
open ThorExpressions (Pack Out Value)
open ThorFrontInfer (Ty)
set_option maxHeartbeats 2400000

structure Spec where
  ty : Ty
  shape : Shape
  optionalTail : Option Ty := none
  deriving DecidableEq

def Spec.results (s : Spec) := s.ty :: s.optionalTail.toList
def primary (s : Spec) (xs : Pack) : Option Value :=
  if xs.map Value.ty == s.results then xs.head? else none

theorem single (s : Spec) (xs v) :
    primary s xs = some v ↔
    xs.map Value.ty = s.results ∧ xs.head? = some v := by
  unfold primary
  split <;> simp_all

structure Resources where
  deadline : Nat := 0
  elapsed : Nat := 0
  limit : Nat
  produced : Nat := 0
  cancelled : Bool := false
  crashed : Bool := false
  malformed : Bool := false
  deriving DecidableEq

def interrupt (r : Resources) : Option Problem :=
  if r.cancelled then some .failed
  else if r.deadline != 0 && decide (r.deadline ≤ r.elapsed) then some .timeout
  else if r.produced > r.limit then some .oversized
  else if r.crashed then some .failed
  else if r.malformed then some .malformed
  else none

theorem clear (r) : interrupt r = none ↔
    r.cancelled = false ∧ (r.deadline = 0 ∨ r.elapsed < r.deadline) ∧
    r.produced ≤ r.limit ∧ r.crashed = false ∧ r.malformed = false := by
  simp [interrupt]; grind

theorem unlimited (r : Resources) : interrupt {r with deadline := 0} ≠ some .timeout := by
  simp [interrupt]; grind

abbrev Answer := Option (Except Problem Frozen)

def read (native : Bool) (s : Spec) : Out World → Answer
  | .ok w xs =>
    match primary s xs >>= freeze native w s.shape with
    | some v => some (.ok v)
    | none => some (.error .malformed)
  | .leave k _ => if k = 4 then none else some (.error .failed)
  | .diverge _ => none

def attempt (native : Bool) (s : Spec) (r : Resources) (out : Out World) : Answer :=
  match interrupt r with
  | some why => some (.error why)
  | none => read native s out

theorem same (s r out) : attempt true s r out = attempt false s r out := by
  have e : ∀ w, freeze true w s.shape = freeze false w s.shape := fun w => funext (frozen w s.shape)
  cases out <;> simp [attempt,read,e]

theorem captured {s r out v} (ok : attempt true s r out = some (.ok v)) :
    interrupt r = none ∧ v.valid ∧ v.ty = s.ty ∧ v.shape = s.shape ∧
    ∃ w xs x, out = .ok w xs ∧ primary s xs = some x ∧
      capture (memory w) s.shape x.cells = some v.data := by
  rw [same] at ok
  cases fail : interrupt r with
  | some e => simp [attempt,fail] at ok
  | none =>
    cases out with
    | leave k w => simp [attempt,fail,read] at ok
    | diverge => simp [attempt,fail,read] at ok
    | ok w xs =>
      cases choose : primary s xs with
      | none => simp [attempt,fail,read,choose] at ok
      | some x =>
        cases hit : freeze false w s.shape x with
        | none => simp [attempt,fail,read,choose,hit] at ok
        | some z =>
          simp [attempt,fail,read,choose,hit] at ok
          subst z
          obtain ⟨good,ty,shape⟩ := valid hit
          have head := (single ..).mp choose
          have ty' : x.ty = s.ty := by
            cases xs <;> simp [Spec.results] at head; grind
          refine ⟨rfl,good,ty.trans ty',shape,w,xs,x,rfl,choose,?_⟩
          have wt : well s.shape := by simp [Frozen.valid,shape] at good; exact good.1
          cases h : capture (memory w) s.shape x.cells <;> simp [freeze,guard,wt,h] at hit
          subst v
          rfl

theorem pending {t : History} (stable : Stable t) (s r) (ok : interrupt r = none) :
    Diverges t ↔ ∀ i j, attempt true s r (t i j) = none := by
  rw [ThorInvokeHistory.outcome stable]
  constructor
  · intro no i j
    unfold attempt
    rw [ok]
    cases eq : t i j with
    | ok w xs => exact (no ⟨_,⟨fun _ => by simp [ThorInvokeFrame.suspend],i,j,eq⟩,fun _ => by simp⟩).elim
    | leave k w =>
      by_cases h : k = 4
      · simp [read,h]
      · exact (no ⟨_,⟨fun _ => by simp [ThorInvokeFrame.suspend,h],i,j,eq⟩,fun _ => by simp⟩).elim
    | diverge => rfl
  · rintro all ⟨v,⟨settled,i,j,eq⟩,term⟩
    have q := all i j
    rw [eq] at q
    cases v with
    | ok w xs => simp [attempt,ok,read] at q; grind
    | leave k w =>
      have h : k ≠ 4 := by simpa [ThorInvokeFrame.suspend] using settled w
      simp [attempt,ok,read,h] at q
    | diverge w => exact term w rfl

theorem eventual {t : History} (stable : Stable t) {out} (done : Completes t out) (s r) :
    ∃ d, ∀ i j, attempt true s r (t (d+i) (d+j)) = attempt false s r out := by
  obtain ⟨d,e⟩ := ThorInvokeHistory.diagonal stable done.1
  exact ⟨d,fun i j => by rw [e,same]⟩

inductive Result where
  | residual
  | error (site : ThorTyped.Site) (why : Problem)
  | pending
  | ready (out : Output)
  deriving DecidableEq

def publish (s : Facts) : Answer → Result
  | none => .pending
  | some (.error why) => .error s.site why
  | some (.ok v) =>
    if family v.shape != s.family || !v.valid then .error s.site .malformed
    else match emit s.constant v with
      | some out => .ready out
      | none => .error s.site .constant

def choose (o s ready) :=
  match select o s with
  | .start => if (ready : Bool) then Decision.start else preparation s
  | d => d

def stage (o s ready) (helper : Unit → Answer) :=
  match choose o s ready with
  | .start => publish s (helper ())
  | .deferCall => .residual
  | .refuse why => .error s.site why

theorem noRetry {o s b f why} (start : choose o s b = .start)
    (failure : f () = some (Except.error why : Except Problem Frozen)) :
    stage o s b f = .error s.site why := by simp [stage,start,failure,publish]

theorem forced {o s ready f} (req : s.explicitRun = true ∨ s.constant = true) :
    stage o s ready f ≠ .residual := by
  have a := mandatory (o := o) req
  have b : preparation s ≠ .deferCall := by rw [Ne,prepared]; grind
  unfold stage choose
  cases e : select o s <;> simp [e] at a ⊢
  cases ready <;> cases k : preparation s <;>
    simp [k,publish] at b ⊢ <;> grind

theorem before {o s ready f} (ok : stage o s ready f = .residual) :
    optional s ∧ choose o s ready = .deferCall := by
  constructor
  · have h := mt (forced (o := o) (ready := ready) (f := f)) (fun ne => ne ok)
    simpa [ThorStageDemand.optional] using h
  · unfold stage at ok
    cases hx : choose o s ready <;> simp [hx,publish] at ok ⊢ <;> grind

end ThorStageExecute

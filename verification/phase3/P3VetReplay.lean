import P3Verdicts
import P3VetConfiguration

/- The source judgment Safe/Failure is independent of the analysis.
   Separately require fidelity to the path queue and the actual report
   in this invocation. See memory_verdict.rs, analyze and Startup.finish. -/
namespace Production.Vetting.Replay
open PartC Native
set_option autoImplicit false

def pathLimit := 32

inductive Finish where
  | exhausted
  | invariant
  | witnessed (trace : List Site)
  | unresolved
  deriving DecidableEq

-- 'left' counts unstarted paths. Ending on an unresolved path must
-- not masquerade as exhaustion even if no other work is queued.
def visit (left fuel : Nat) (stalled : Bool) : List Visit → Option Finish
  | [] => if left = 0 then some (if stalled then .unresolved else .exhausted) else none
  | v :: vs =>
    if left = 0 then none else
    match v with
    | .invariant => if vs.isEmpty && !stalled then some .invariant else none
    | .budget => if vs.isEmpty && fuel == 0 then some .unresolved else none
    | .violation tr =>
      if fuel > 0 && vs.isEmpty && !tr.isEmpty then some (.witnessed tr) else none
    | .fork => if fuel = 0 then none else visit (left+1) (fuel-1) stalled vs
    | .ended => if fuel = 0 then none else visit (left-1) (fuel-1) stalled vs
    | .blocked => if fuel = 0 then none else visit (left-1) (fuel-1) true vs

def run (a : Analysis) : Option Finish :=
  if a.mains = 1 then visit 1 pathLimit false a.visits
  else if a.visits.isEmpty then some .unresolved else none

def ready (a : Analysis) := a.mains == 1 && a.preflight && a.startup

def Finish.witness : Finish → Bool
  | .witnessed _ => true
  | _ => false

def Finish.trace : Finish → List Site
  | .witnessed tr => tr
  | _ => []

def decision (a : Analysis) (f : Finish) :=
  label (VetVerdict.decideProject (ready a) f.witness (f == .exhausted) (f == .invariant))

-- A usable prefix of the analysis is NOT an entry proof. An independent
-- invariant may replace the whole search, including its unexplored work.
def prediction (a : Analysis) : Option (Verdict × List Site) := do
  let f ← run a
  guard (!f.witness || a.preflight)
  return (decision a f, if ready a then f.trace else [])

-- Read flags after grouping operands. Only the last directive wins.
def details (cmd : Argv.Command) := cmd.options.foldl (fun prior opt =>
  if opt.operand.isSome then prior else
  match opt.head with
  | "--unverified" | "--unverified=show" | "--unverified=error" => true
  | "--unverified=summary" => false
  | _ => prior) false

def reasonKey (item : Reason) :=
  (item.1, item.2.map (fun pos => (pos.1,pos.2.1)))

def consistent (c : Argv.Command) (r : Report) : Bool :=
  let a := r.analysis
  prediction a == some (r.verdict,r.trace) &&
  Configuration.agrees c a &&
  a.reasons.all (fun line => !line.1.isEmpty) &&
  decide (a.reasons.map reasonKey).Nodup &&
  r.gaps == a.reasons.length &&
  r.shown == (if details c then a.reasons else []) &&
  r.leaks == a.cleanup.count .definite &&
  r.possibleLeaks == a.cleanup.count .possible &&
  r.cleanupStops == a.cleanup.count .cleanupStop

theorem recorded {c r} (ok : consistent c r) :
    prediction r.analysis = some (r.verdict,r.trace) := by
  simp only [consistent,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.1.1.1.1.1.1

theorem configured {c r} (ok : consistent c r) : Configuration.agrees c r.analysis := by
  simp only [consistent,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1.1.2

theorem replayed {c r} (ok : consistent c r) :
    ∃ f, run r.analysis = some f ∧ decision r.analysis f = r.verdict ∧
      (if ready r.analysis then f.trace else []) = r.trace := by
  have seen := recorded ok
  unfold prediction at seen
  obtain ⟨f,read,rest⟩ := Option.bind_eq_some_iff.mp seen
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨f,read,Prod.mk.inj (Option.some.inj eq)⟩

theorem started {c r} (ok : consistent c r) (closed : r.verdict ≠ .undetermined) :
    ready r.analysis = true := by
  obtain ⟨f,_,eq,_⟩ := replayed ok
  cases h : ready r.analysis with
  | true => rfl
  | false =>
    apply False.elim
    apply closed
    rw [← eq,decision,h]
    rfl

theorem alternatives {c r} (ok : consistent c r) (good : r.verdict = .safe) :
    run r.analysis = some .exhausted ∨ run r.analysis = some .invariant := by
  have h := started ok (by rw [good]; decide)
  obtain ⟨f,read,eq,_⟩ := replayed ok
  rw [decision,h,good] at eq
  cases f with
  | exhausted => exact .inl read
  | invariant => exact .inr read
  | witnessed | unresolved => contradiction

theorem trace {c r} (ok : consistent c r) (bad : r.verdict = .unsafeCode) :
    run r.analysis = some (.witnessed r.trace) := by
  have h := started ok (by rw [bad]; decide)
  obtain ⟨f,read,eq,tr⟩ := replayed ok
  rw [decision,h,bad] at eq
  simp only [h,↓reduceIte] at tr
  cases f with
  | witnessed => rw [← tr]; exact read
  | exhausted | invariant | unresolved => contradiction

theorem uncertain {c r} (ok : consistent c r) :
    r.verdict = .undetermined ↔ ready r.analysis = false ∨ run r.analysis = some .unresolved := by
  obtain ⟨f,read,eq,_⟩ := replayed ok
  rw [← eq,read,decision]
  cases ready r.analysis <;> cases f <;>
    simp [label,VetVerdict.decideProject,Finish.witness,beq_iff_eq]

end Production.Vetting.Replay

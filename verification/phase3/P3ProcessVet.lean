import P3Process

/- The analyzer's observed path decisions and the renderer's output are
   different data. Keep them apart until the renderer actually publishes
   its decision. Neither side is calculated from the expected verdict. -/
namespace Production.Standard.Provision.Process
open PartC Native
set_option autoImplicit false

structure Display where
  verdict : Verdict
  trace : List Site
  gaps : Nat
  leaks : Nat
  possibleLeaks : Nat
  cleanupStops : Nat
  shown : List Reason
  deriving DecidableEq

def Display.attach (d : Display) (a : Analysis) : Report :=
  ⟨d.verdict,d.trace,d.gaps,d.leaks,d.possibleLeaks,d.cleanupStops,d.shown,a⟩

def display (r : Report) : Display :=
  ⟨r.verdict,r.trace,r.gaps,r.leaks,r.possibleLeaks,r.cleanupStops,r.shown⟩

inductive Evidence where
  | visit (v : Visit)
  | reason (reason : Reason)
  | finding (f : Finding)
  deriving DecidableEq

def add (a : Analysis) : Evidence → Analysis
  | .visit v => {a with visits := a.visits ++ [v]}
  | .reason r => {a with reasons := a.reasons ++ [r]}
  | .finding f => {a with cleanup := a.cleanup ++ [f]}

structure Session where
  mains : Nat
  preflight : Bool
  observations : List Evidence := []
  deriving DecidableEq

def Session.result (s : Session) (startup : Bool) : Analysis :=
  s.observations.foldl add ⟨s.mains,s.preflight,[],startup,[],[]⟩

def visits : List Evidence → List Visit :=
  List.filterMap fun e => match e with | .visit v => some v | _ => none

def reasons : List Evidence → List Reason :=
  List.filterMap fun e => match e with | .reason r => some r | _ => none

def findings : List Evidence → List Finding :=
  List.filterMap fun e => match e with | .finding f => some f | _ => none

theorem ordered (a : Analysis) (xs : List Evidence) :
    xs.foldl add a = {a with visits := a.visits ++ visits xs, reasons := a.reasons ++ reasons xs, cleanup := a.cleanup ++ findings xs} := by
  induction xs generalizing a with
  | nil => simp [visits,reasons,findings]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases x <;> simp [add,visits,reasons,findings,List.append_assoc]

theorem recorded (s : Session) (b : Bool) : s.result b =
    ⟨s.mains,s.preflight,visits s.observations,b,reasons s.observations,findings s.observations⟩ := by
  simp only [Session.result,ordered,List.nil_append]

-- A source rewrite may start a second analysis. A discarded analysis
-- has no report. It contributes no path, finding or reason to a later
-- report. Interleaving analyses is not part of the ordinary driver.
inductive Mark where
  | start (mains : Nat) (preflight : Bool)
  | evidence (e : Evidence)
  | discard
  | printed (startup : Bool) (body : Display)
  deriving DecidableEq

def account : Option Session → Mark → Option (Option Session × Option Report)
  | none, .start n p => some (some ⟨n,p,[]⟩,none)
  | some s, .evidence e => some (some {s with observations := s.observations ++ [e]},none)
  | some _, .discard => some (none,none)
  | some s, .printed ok d => some (none,some (d.attach (s.result ok)))
  | _, _ => none

theorem printed {s m next r} (h : account s m = some (next,some r)) :
    ∃ a ok, s = some a ∧ m = .printed ok (display r) ∧ next = none ∧
      r.analysis = a.result ok := by
  cases s <;> cases m <;> simp [account] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem comparison {s m next r cmd} (h : account s m = some (next,some r))
    (checked : Vetting.Replay.consistent cmd r) :
    ∃ a ok, s = some a ∧ m = .printed ok (display r) ∧
      Vetting.Replay.prediction (a.result ok) = some (r.verdict,r.trace) ∧
      r.gaps = (reasons a.observations).length ∧
      r.leaks = (findings a.observations).count .definite ∧
      r.possibleLeaks = (findings a.observations).count .possible ∧
      r.cleanupStops = (findings a.observations).count .cleanupStop := by
  obtain ⟨a,ok,rfl,rfl,_,h⟩ := printed h
  refine ⟨a,ok,rfl,rfl,by rw [← h]; exact Vetting.Replay.recorded checked,?_⟩
  simp only [Vetting.Replay.consistent,Bool.and_eq_true,beq_iff_eq,h,recorded] at checked
  exact ⟨checked.1.1.1.1.2,checked.1.1.2,checked.1.2,checked.2⟩

end Production.Standard.Provision.Process

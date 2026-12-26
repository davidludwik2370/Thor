import P3Meaning

/- Required source computations run before executing the delivered
   program. Use the same expression, call and cleanup dynamics. The
   independent host computation has no cache state, compiler process,
   selected target program, native deadline or search budget. -/
namespace Production.Host
open PartC
open ThorShipReads (run)
set_option autoImplicit false

structure Job where
  entry : EntryPoint
  procedures : Eval.Table
  -- The source context fixes the allowed choices before translation.
  choices : Nat → Nat

def Job.initial (j : Job) : Eval.State := ⟨j.entry.initial,j.entry.body,[]⟩
def Job.step (j : Job) (n : Nat) := Eval.tick j.procedures (j.choices n)

structure End where
  effects : List Effect
  reason : Stop
  final : Shared
  deriving DecidableEq

-- Both the general control language and the typed source interpreter
-- use one notion of a required host computation. The step number selects
-- the next external choice. It is never a deadline.
structure Process where
  Control : Type
  initial : Control
  step : Nat → Control → Tick Control

def Job.process (j : Job) : Process := ⟨Eval.State,j.initial,j.step⟩

namespace Process

-- One step per clock tick, including every silent transition. The
-- index is only a way of enumerating finite derivations.
def eval (j : Process) : Nat → Nat → j.Control → Option End
  | 0,_,_ => none
  | k+1,n,q =>
    match j.step n q with
    | .advance effect next =>
      (eval j k (n+1) next).map fun out => {out with effects := effect.toList ++ out.effects}
    | .halt stop state => some ⟨[],stop,state⟩

theorem stable {j k n q result} (h : eval j k n q = some result) (more) :
    eval j (k+more) n q = some result := by
  induction k generalizing n q result with
  | zero => contradiction
  | succ k ih =>
    rw [Nat.succ_add,eval]
    rw [eval] at h
    split at h
    · obtain ⟨z,ran,rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [ih ran,Option.map_some]
    · exact h

theorem unique {j k n q result m other} (a : eval j k n q = some result)
    (b : eval j m n q = some other) : result = other := by
  have h := stable b k
  rw [Nat.add_comm] at h
  exact Option.some.inj ((stable a m).symm.trans h)

noncomputable def result (j : Process) : Option End := by
  classical
  exact if h : ∃ z k, eval j k 0 j.initial = some z then some h.choose else none

theorem finished {j z} : result j = some z ↔ ∃ k, eval j k 0 j.initial = some z := by
  unfold result
  split
  · rename_i h
    constructor
    · intro eq; cases eq; exact h.choose_spec
    · rintro ⟨k,hit⟩
      obtain ⟨_,found⟩ := h.choose_spec
      exact congrArg some (unique found hit)
  · rename_i none
    exact iff_of_false (by simp) (fun h => none ⟨_,h⟩)

-- Only genuine unbounded execution excludes a required job. A missing
-- procedure, trap, invalid jump or other finite failure is a terminal
-- observation. It cannot make the resource assumption false.
def Continues (j : Process) :=
  ∃ states : Nat → j.Control, states 0 = j.initial ∧
    ∀ n, ∃ e, j.step n (states n) = .advance e (states (n+1))

def state (j : Process) : Nat → j.Control
  | 0 => j.initial
  | n+1 => match j.step n (state j n) with
    | .advance _ q => q
    | .halt _ _ => state j n

theorem diverges (j : Process) : result j = none ↔ Continues j := by
  constructor
  · intro missing
    have no (n k : Nat) : eval j k n (state j n) = none := by
      induction n generalizing k with
      | zero =>
        cases h : eval j k 0 (state j 0) with
        | none => rfl
        | some z => rw [finished.mpr ⟨k,h⟩] at missing; contradiction
      | succ n ih =>
        have h := ih (k+1)
        rw [eval] at h
        rw [state]
        split <;> rename_i step <;> simp [step] at h
        exact h
    refine ⟨state j,rfl,fun n => ?_⟩
    have h := no n 1
    rw [eval] at h
    rw [state]
    split <;> rename_i step
    · exact ⟨_,step⟩
    · rw [step] at h; contradiction
  · rintro ⟨states,zero,adv⟩
    have no (k n : Nat) : eval j k n (states n) = none := by
      induction k generalizing n with
      | zero => rfl
      | succ k ih =>
        obtain ⟨e,step⟩ := adv n
        simp [eval,step,ih]
    cases h : result j with
    | none => rfl
    | some z =>
      obtain ⟨k,done⟩ := finished.mp h
      rw [← zero,no] at done
      contradiction

end Process

abbrev eval (j : Job) := Process.eval j.process
noncomputable abbrev result (j : Job) := Process.result j.process
abbrev Continues (j : Job) := Process.Continues j.process

theorem finished {j z} : result j = some z ↔ ∃ k, eval j k 0 j.initial = some z :=
  Process.finished

theorem diverges (j : Job) : result j = none ↔ Continues j := Process.diverges _

theorem executes {j k n q result} (h : eval j k n q = some result) :
    Observed (Eval.motion j.procedures) q (.finite result.effects result.reason result.final) := by
  induction k generalizing n q result with
  | zero => contradiction
  | succ k ih =>
    rw [eval,Process.eval] at h
    split at h <;> rename_i eq
    · obtain ⟨z,ran,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨r,steps,last⟩ := ih ran
      exact ⟨r,.cons ⟨j.choices n,eq⟩ steps,last⟩
    · cases h
      exact ⟨q,.nil _,j.choices n,eq⟩

end Production.Host

namespace Production.Host
open PartC
open ThorShipReads (run)
set_option autoImplicit false

-- A source program supplies its runtime clauses. Only the job scheduler
-- supplies the compile-time trace, including the empty trace.
structure Runtime where
  abi : Public
  procedures : Eval.Table
  enter : Context → Option EntryPoint
  requiredChoices : Context → Observation → Prop

def Runtime.program (rt : Runtime) (es : List Effect) : Program :=
  ⟨rt.abi,rt.procedures,rt.enter,rt.requiredChoices,fun actual => actual = es⟩

inductive Demand where
  | value
  | statement
  deriving DecidableEq

def answer (mode : Demand) : Stop → Option (List Value)
  | .returned vs =>
    match mode with
    | .value => match vs with
      | [v] => some [v]
      | _ => none
    | .statement => some []
  | _ => none

theorem one {r vs} : answer .value r = some vs ↔ ∃ v, vs = [v] ∧ r = .returned [v] := by
  cases r <;> try simp [answer]
  split <;> simp_all [eq_comm]

-- A false guard chooses a separate continuation when constructing
-- the plan. A demanded computation cannot change its own failure mode.
-- 'unsupported' is a gap, even on a well-formed input.
inductive Plan where
  | unsupported
  | refuse (first : Cause) (rest : List Cause)
  | ready (rt : Runtime)
  | ask (q : ThorShipReads.Query) (rest : ThorShipReads.Value → Plan)
  | compute (mode : Demand) (site : Site) (job : Job) (rest : List Value → Shared → Plan)

-- A host trap belongs to the demanded request. A different source
-- operation inside the helper is a related location, never the primary.
def jobCause (whereAt : Site) (outcome : Stop) : Cause :=
  let rule := match outcome with
    | .returned _ => "host-result-count"
    | _ => "host-failure"
  let related := match outcome with
    | .trapped p _ => if p == whereAt then [] else [p]
    | _ => []
  ⟨"comptime",rule,whereAt,related⟩

def error (site : Site) (why : Stop) : Reading :=
  .rejects (jobCause site why) []

-- Distinguish a blocked semantic interpretation from a positive
-- finding of divergence. Only the latter returns a completed 'none'.
noncomputable def schedule (prior : List Effect) : Plan → ThorShipReads.Task (Option Reading)
  | .unsupported => .fail
  | .refuse c cs => .done (some (.rejects c cs))
  | .ready rt => .done (some (.accepts (rt.program prior)))
  | .ask q rest => .ask q fun v => schedule prior (rest v)
  | .compute mode site j rest =>
    match result j with
    | none => .done none
    | some z =>
      match answer mode z.reason with
      | none => .done (some (error site z.reason))
      | some vs => schedule (prior ++ z.effects) (rest vs z.final)

noncomputable def analyze (plan : Plan) : ThorShipReads.Task Reading :=
  ThorShipReads.bind (schedule [] plan) fun
    | none => .fail
    | some ans => .done ans

theorem returns {w p r} : run w (analyze p) = some r ↔ run w (schedule [] p) = some (some r) := by
  rw [analyze,ThorShipReads.chain]
  cases run w (schedule [] p) with
  | none => simp
  | some r => cases r <;> simp [run]

theorem noRetry {j z} (done : result j = some z) {mode}
    (bad : answer mode z.reason = none) (site next prior) :
    schedule prior (.compute mode site j next) = .done (some (error site z.reason)) := by
  rw [schedule,done]
  simp [bad]

-- A finite host computation can request more work, but only on the
-- actual returned values and the heap that survived its cleanup.
inductive Accepted (w : ThorShipReads.World) : Plan → List Effect → Runtime → Prop
  | ready (rt) : Accepted w (.ready rt) [] rt
  | ask {q rest v es rt} (read : w q = some v) (next : Accepted w (rest v) es rt) :
      Accepted w (.ask q rest) es rt
  | step {j time z mode vs next es rt} (site)
      (ran : eval j time 0 j.initial = some z) (reply : answer mode z.reason = some vs)
      (later : Accepted w (next vs z.final) es rt) :
      Accepted w (.compute mode site j next) (z.effects ++ es) rt

theorem trace {w plan prior code}
    (done : run w (schedule prior plan) = some (some (.accepts code))) :
    ∃ es rt, Accepted w plan es rt ∧ code = rt.program (prior ++ es) := by
  induction plan generalizing prior with
  | unsupported | refuse => simp [schedule,run] at done
  | ready rt =>
    rw [schedule,run] at done
    cases done
    exact ⟨[],rt,.ready rt,by rw [List.append_nil]⟩
  | ask q rest ih =>
    rw [schedule,run] at done
    obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨es,rt,ran,ok⟩ := ih v k
    exact ⟨es,rt,.ask h ran,ok⟩
  | compute mode site job next ih =>
    rw [schedule] at done
    split at done
    · simp [run] at done
    rename_i z hit
    split at done
    · simp [run,error] at done
    rename_i vs reply
    obtain ⟨n,used⟩ := finished.mp hit
    obtain ⟨es,rt,ran,ok⟩ := ih vs z.final done
    exact ⟨_,rt,.step site used reply ran,by rw [ok,List.append_assoc]⟩

theorem replay {w plan es rt} (ok : Accepted w plan es rt) (prior) :
    run w (schedule prior plan) = some (some (.accepts (rt.program (prior ++ es)))) := by
  induction ok generalizing prior with
  | ready => simp [schedule,run]
  | ask read _ ih => simp only [schedule,run,read,Option.bind_some]; exact ih _
  | step site used reply _ ih =>
    simp only [schedule,finished.mpr ⟨_,used⟩,reply]
    rw [← List.append_assoc]
    exact ih _

inductive Diverges (w : ThorShipReads.World) : Plan → Prop
  | here {j} (mode site next) (infinite : Continues j) : Diverges w (.compute mode site j next)
  | ask {q rest v} (read : w q = some v) (next : Diverges w (rest v)) : Diverges w (.ask q rest)
  | step {j time z mode vs next} (site)
      (ran : eval j time 0 j.initial = some z) (reply : answer mode z.reason = some vs)
      (later : Diverges w (next vs z.final)) : Diverges w (.compute mode site j next)

theorem infinite {w plan prior} :
    run w (schedule prior plan) = some none ↔ Diverges w plan := by
  constructor
  · intro h
    induction plan generalizing prior with
    | unsupported | refuse | ready => simp [schedule,run] at h
    | ask q rest ih =>
      rw [schedule,run] at h
      obtain ⟨v,seen,ok⟩ := Option.bind_eq_some_iff.mp h
      exact .ask seen (ih v ok)
    | compute mode site job next ih =>
      rw [schedule] at h
      split at h
      · exact .here _ _ _ ((diverges job).mp (by assumption))
      · rename_i z hit
        split at h
        · simp [run] at h
        rename_i vs reply
        obtain ⟨n,used⟩ := finished.mp hit
        exact .step site used reply (ih vs z.final h)
  · intro h
    induction h generalizing prior with
    | here _ _ _ inf => simp only [schedule,(diverges _).mpr inf,run]
    | ask read _ ih => simp only [schedule,run,read,Option.bind_some]; exact ih
    | step site used reply _ ih =>
      simp only [schedule,finished.mpr ⟨_,used⟩,reply]
      exact ih

end Production.Host

import ThorHelperFormat
import ThorHelperCollect
import ThorHelperRatio
import ThorHelperWorkers

/- Lower helper sites to executable instruction data. The source observes
   a canonical sequence of worker rows. The target uses an arbitrary
   completed lane history, with no order-equality assumption. -/
namespace ThorHelperCode
open ThorHelperEffects
open ThorExpressions (Pack Value Sig Engine Link Out)
open ThorHelperWorkers (Request dispatch bank)
variable {W : Type}

abbrev Field (W : Type) := ThorHelperFormat.Part W Pack Pack
abbrev Each (W : Type) := ThorHelperCollect.Loop W Pack Pack
abbrev Run (r : Request) := ∀ w, dispatch r = some w →
  { log : List ThorSchedule.Entry // ThorSchedule.Run (bank r w) log }

inductive Data where
  | text (t : List Char)
  | collected (xs : List Pack)
  | integer (z : Int)
  | ratio (q : Rat)
  | jobs (xs : List (Option Pack))
  deriving DecidableEq

inductive Source (W : Type) where
  | format (parts : List (Field W))
  | build (loop : Each W)
  | int (op : ThorHelperInteger.Op) (a b : Int)
  | rat (op : ThorHelperRatio.Op) (a b : Rat)
  | map (request : Request) (row : Nat → Pack)

inductive Instr (W : Type) where
  | buffer (calls : List (ThorHelperFormat.Instr W Pack))
  | loop (load : Act W (List (Act W Pack))) (visit : Act W Pack → Act W (List Pack))
         (indexMax : Option Nat) (invalid : Nat)
  | integer (op : ThorHelperInteger.Op) (a b : Int)
  | ratio (op : ThorHelperRatio.Op) (a b : Rat)
  | spawn (request : Request) (row : Nat → Pack)

def lower : Source W → Instr W
  | .format xs => .buffer (xs.map ThorHelperFormat.emit)
  | .build l => .loop l.input (ThorHelperCollect.invoke l) l.top l.invalid
  | .int op a b => .integer op a b
  | .rat op a b => .ratio op a b
  | .map r f => .spawn r f

structure Runtime where
  stopped : Nat
  fault : ThorHelperInteger.Fault → Nat
  schedule : (r : Request) → Run r

def wrap {A : Type} (f : A → Data) (out : Step W A) :=
  bind out (fun a w => .ok w (f a))

def number {A : Type} (rt : Runtime) (f : A → Data) (x : Except ThorHelperInteger.Fault A) :
    Act W Data := fun w => match x with
  | .ok a => .ok w (f a)
  | .error e => .leave (failureCode (rt.fault e)) w

def evaluate (rt : Runtime) : Source W → Act W Data
  | .format xs,w => wrap .text (join (xs.map ThorHelperFormat.spec) w)
  | .build l,w => wrap .collected (ThorHelperCollect.spec l w)
  | .int op a b,w => number rt .integer (ThorHelperInteger.value op a b) w
  | .rat op a b,w => number rt .ratio (ThorHelperRatio.value op a b) w
  | .map r f,w =>
    if r.requested < 0 ∨ ThorHelperWorkers.output r = false then .leave (failureCode rt.stopped) w
    else .ok w (.jobs (((List.range r.count).map f).map some))


def execute (rt : Runtime) : Instr W → Act W Data
  | .buffer xs,w => wrap .text (push (xs.map ThorHelperFormat.run) [] w)
  | .loop load visit top err,w => wrap .collected (bind (load w) fun reads u =>
    if top.all (ThorHelpers.fits reads.length) then push (reads.map visit) [] u else .leave (failureCode err) u)
  | .integer op a b,w => number rt .integer (ThorHelperInteger.binary op a b) w
  | .ratio op a b,w => number rt .ratio (ThorHelperRatio.binary op a b) w
  | .spawn r f,w =>
    match h : dispatch r with
    | none => .leave (failureCode rt.stopped) w
    | some k => .ok w (.jobs (ThorHelperWorkers.collect r.count f (rt.schedule r k h).val))

theorem declined (r) : dispatch r = none ↔
    r.requested < 0 ∨ ThorHelperWorkers.output r = false := by
  cases e : ThorHelperWorkers.count r with
  | none =>
    unfold ThorHelperWorkers.count ThorParallel.workers at e
    have h : r.requested < 0 := by split at e <;> simp_all <;> grind
    simp [dispatch,h,ThorHelperWorkers.count,ThorParallel.workers]
  | some n =>
    have h := (ThorParallel.count_bounds _ _ _ _ _ _ _ e).1
    unfold dispatch
    simp only [e,Option.bind_eq_bind,Option.bind_some,Int.not_lt.mpr h,false_or]
    cases ThorHelperWorkers.output r <;> simp <;> split <;> simp

theorem emitted (rt : Runtime) (x : Source W) : execute rt (lower x) = evaluate rt x := by
  funext w
  cases x with
  | format xs => simp only [lower,execute,evaluate,ThorHelperFormat.interpolation]
  | build l => rw [evaluate,← ThorHelperCollect.comprehension]; rfl
  | int op a b => simp [lower,execute,evaluate,ThorHelperInteger.exact]
  | rat op a b => simp [lower,execute,evaluate,ThorHelperRatio.exact]
  | map r f =>
    simp only [lower,execute,evaluate,← declined]
    split
    · simp_all
    · rename_i k h
      rw [(ThorHelperWorkers.execution f h (rt.schedule r k h).property).2.2.2.1]
      simp [h]

-- A typed interface separates physical representation and allocator
-- choices from the operation. A malformed store can never publish a pack.
structure Site (W I : Type) where
  sig : Sig
  invalid : Nat
  prepare : Pack → I
  store : Data → Act W Pack

def emit (s : Site W (Source W)) : Site W (Instr W) :=
  ⟨s.sig,s.invalid,lower ∘ s.prepare,s.store⟩

def finish (types : ThorExpressions.Shape) (err : Nat) : Step W Pack → Out W
  | .ok w xs => if xs.map Value.ty == types then .ok w xs else .leave (failureCode err) w
  | .leave n w => .leave n w
  | .diverge w => .diverge w

def machine {I : Type} (sem : I → Act W Data) : Engine W (Site W I) :=
  ⟨Site.sig,fun s args w =>
    if args.map Value.ty == s.sig.args then
      finish s.sig.results s.invalid (bind (sem (s.prepare args) w) s.store)
    else .leave (failureCode s.invalid) w⟩

theorem link (rt) : Link (machine (evaluate (W:=W) rt)) (machine (execute rt)) emit := by
  constructor
  · intros; rfl
  · intro i xs w _ u vs h
    simp only [machine] at h ⊢
    split at h
    · unfold finish at h
      split at h
      · split at h <;> simp_all
      · contradiction
      · contradiction
    · contradiction
  · intro i xs w
    simp [machine,emit,emitted]


-- Explicit witness, so the schedule parameter cannot make the link
-- vacuous. Take all jobs on a lane before advancing to its successor.
theorem serial (q : ThorSchedule.Bank A) : ThorSchedule.Run q q.flatten := by
  induction q with
  | nil =>
    apply ThorSchedule.Run.stop
    intro x t e
    have h := ThorSchedule.decreases e
    simp at h
  | cons xs rest ih =>
    induction xs with
    | nil =>
      suffices lift : ∀ (a : ThorSchedule.Bank A) (log : List A), ThorSchedule.Run a log →
          ThorSchedule.Run ([]::a) log from lift rest _ ih
      intro a log s
      induction s with
      | stop done =>
        apply ThorSchedule.Run.stop
        intro x t e
        have h := ThorSchedule.decreases e
        simp [ThorSchedule.progress done] at h
      | more step _ prior =>
        cases step with
        | take pre post x xs => exact .more (.take ([]::pre) post _ xs) prior
    | cons x xs prior => exact .more (.take [] rest x xs) prior

def localSchedule (r : Request) : Run r :=
  fun w _ => ⟨_,serial (bank r w)⟩

end ThorHelperCode

import ThorRenderHost
import ThorPlaceComposition

/- The same runtime world crosses nested calls, helper boundaries, control
   flow and scoped cleanup. Only the selected continuation may run. -/
namespace ThorRenderExecution
open ThorHelperEffects (Act Step bind close)
open ThorHelperCode (Runtime Data)
open ThorHelperProgram (Input history)
open ThorCompositionPilot (World)
open ThorExpressions (Pack)
set_option maxRecDepth 8192

-- A call can read storage changed by a previous action. Never reuse the
-- initial world in a plan built before execution.
def call (native : Bool) (rt : Runtime) (i : Input) : Act World Pack := fun w =>
  match history native rt {i with initial := w} i.loops i.depth with
  | .ok u xs => .ok u xs
  | .leave n u => .leave n u
  | .diverge u => .diverge u

theorem called (rt i) : call true rt i = call false rt i := by
  funext w
  simp only [call,(ThorHelperProgram.composition rt {i with initial := w}).1]

-- A register may feed a helper, a later call, or a branch guard. Source
-- scopes register cleanup in encounter order. Code stores an unwind stack.
abbrev Register := Sum Pack Data
inductive Expr where
  | invoke (i : Input)
  | helper (h : ThorHelperCode.Source World)
  | operand (o : ThorHelperProgram.Operand)
  | via (arg : Expr) (body : Register → Expr)
  | branch (arg : Expr) (test : Register → Bool) (yes no : Expr)
  | scope (releases : List (World → World)) (body : Expr)

inductive Code where
  | invoke (i : Input)
  | helper (h : ThorHelperCode.Instr World)
  | operand (o : ThorHelperProgram.Operand)
  | bind (arg : Code) (body : Register → Code)
  | unwind (stack : List (World → World)) (body : Code)

def emit : Expr → Code
  | .invoke i => .invoke i
  | .helper h => .helper (ThorHelperCode.lower h)
  | .operand o => .operand o
  | .via x k => .bind (emit x) (fun r => emit (k r))
  | .branch x test y n => .bind (emit x) (fun r => if test r then emit y else emit n)
  | .scope actions x => .unwind actions.reverse (emit x)

def pack {A} (inj : A → Register) (f : Act World A) : Act World Register :=
  fun w => bind (f w) (fun x u => .ok u (inj x))

def evaluate (rt : Runtime) : Expr → Act World Register
  | .invoke i => pack .inl (call false rt i)
  | .helper h => pack .inr (ThorHelperCode.evaluate rt h)
  | .operand o => pack .inl (ThorHelperProgram.operand false o)
  | .via x k => fun w => bind (evaluate rt x w) (fun r => evaluate rt (k r))
  | .branch x test y n => fun w =>
    bind (evaluate rt x w) (fun r => if test r then evaluate rt y else evaluate rt n)
  | .scope actions x => fun w => actions.foldr close (evaluate rt x w)

def execute (rt : Runtime) : Code → Act World Register
  | .invoke i => pack .inl (call true rt i)
  | .helper h => pack .inr (ThorHelperCode.execute rt h)
  | .operand o => pack .inl (ThorHelperProgram.operand true o)
  | .bind x k => fun w => bind (execute rt x w) (fun r => execute rt (k r))
  | .unwind stack x => fun w => stack.foldl (fun r f => close f r) (execute rt x w)

theorem unwind {W A : Type} (actions : List (W → W)) (r : Step W A) :
    actions.reverse.foldl (fun a f => close f a) r = actions.foldr close r := by
  induction actions <;> simp_all

theorem preserved (rt : Runtime) (x : Expr) : execute rt (emit x) = evaluate rt x := by
  induction x with
  | invoke => simp only [emit,execute,called,evaluate]
  | helper => simp only [emit,execute,ThorHelperCode.emitted,evaluate]
  | operand => simp only [emit,execute,ThorHelperProgram.resolved,evaluate]
  | via x k a b => simp only [emit,execute,evaluate,a,b]
  | branch x p y n a b c => simp only [emit,execute,evaluate,a,apply_ite (execute rt),b,c]
  | scope fs x ih => simp only [emit,execute,evaluate,ih,unwind]

-- Lift checked expressions with helper instructions through the actual
-- capture/read/convert/write order used by parallel assignments.
open ThorExpressions (inspect extend lower)
open ThorAssignments (Assignment)
theorem writes (rt lib c sig) (s : Assignment (ThorPlaceOps.Term ThorHelperProgram.Op))
    (ok : ThorPlaceComposition.check
      (ThorExpressionLink.shape (extend (ThorHelperProgram.source rt lib c)
        (ThorPlaceOps.engine false c)).signatureOf) c.word s = true) :
    let g := lower (Sum.map (ThorHelperProgram.emit c) (id : ThorPlaceOps.At → _))
    let src := extend (ThorHelperProgram.source rt lib c) (ThorPlaceOps.engine false c)
    let dst := extend (ThorHelperProgram.target rt lib c) (ThorPlaceOps.engine true c)
    ThorPlaceComposition.check (inspect dst.signatureOf) c.word (ThorAssignments.emit g s) = true ∧
    (∀ w, ThorAssignments.target (ThorExpressions.execute dst sig) c.word (ThorAssignments.emit g s) w =
      ThorAssignments.source (ThorExpressions.evaluate src sig) c.word s w) ∧
    (∀ w u xs, ThorExpressions.execute dst sig (g s.rhs) w = .ok u xs → xs.length = s.dst.length) :=
  ThorPlaceComposition.composed (ThorHelperProgram.supported rt lib c) c sig s ok

open ThorHelperWorkers (Request dispatch bank write)
-- One and the same schedule must justify both output order and shared
-- state. Arbitrary writes into overlapping lanes do not satisfy separation.
theorem workers {A B : Type} (rt : Runtime) {r : Request} {w} (ok : dispatch r = some w)
    (rows : Nat → A) {slots : Nat → Nat} (sep : ∀ i j, slots i = slots j → i = j)
    (change : Nat → B → B) (heap : Nat → B) :
    let log := (rt.schedule r w ok).val
    let action := write slots change
    (log.filterMap ThorSchedule.index).Nodup ∧
    ThorHelperWorkers.collect r.count rows log = ((List.range r.count).map rows).map some ∧
    (log.filterMap ThorSchedule.index).foldl action heap = (List.range r.count).foldl action heap := by
  have run := (rt.schedule r w ok).property
  have h := ThorHelperWorkers.execution rows ok run
  exact ⟨h.2.2.1,h.2.2.2.1,ThorHelperWorkers.actions ok run
    (ThorHelperWorkers.disjoint sep change) heap⟩

end ThorRenderExecution

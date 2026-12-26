import P3GeneralSpecEffects

/- One active call, from the ordinary overload and placement problem
   through the compile-time decision. The reply belongs to the static
   occurrence. Only its publication is repeated at runtime. -/
namespace Production.Standard.General.Spec.Phases
open PartC Source Sequence Fold Application
set_option autoImplicit false

structure Environment where
  native : Native
  defs : Effects.Table
  context : Effects.Model
  linked : Effects.Linked native defs context
  config : Config

structure Call where
  atUse : Site
  selection : Selection.Input
  demand : Fold.Use
  actuals : Operands

-- Project from the same written arguments that were scored. There is
-- no independently supplied list of candidates or replacement callee.
-- A malformed or unavailable argument pack is never executed. Keeping
-- the process total lets an optional runtime call use the same job rule.
def startAt (c : Effects.Model) (site : Site) (a : Operands) (k : Callee) :
    Flow.Config c.project.machine :=
  match supplied a.args, supplied (inputs a k).captures with
  | some vs, some cs => Control.config c.project (Authority.enter a.store (vs ++ cs))
      (.call k site vs) [] 0
  | _, _ => Control.config c.project (Authority.enter a.store [])
      (.action (.stop (.failed "unavailable static argument"))) [] 0

-- The choices are parameters of the source computation. Ranging over
-- them prevents one successful path from settling a nondeterministic job.
def hostJob (c : Effects.Model) (site : Site) (a : Operands) (k : Callee)
    (choices : Nat → Nat) : Host.Process :=
  let m := c.project.machine
  ⟨Flow.Config m,startAt c site a k,fun i q =>
    match Flow.perform m q.1 (m.next q.2 (choices i)) with
    | .inl reason => .halt reason q.1.shared
    | .inr e => if Flow.passes q.1 e.access then .advance e.out e.after
        else .halt (.failed "invalid host access") q.1.shared⟩

structure Selected (env : Environment) (a : Call) (h : Callable.Header)
    (s : Fold.Storage) : Prop where
  tags : a.selection.tags = env.context.tags
  types : a.selection.layouts = env.context.types
  winner : Selection.selects a.selection h
  target : env.context.program.head h.key = some h
  placed : ∃ v, Ranking.candidate a.selection.group h.key = some v ∧
    Variadic.supplies (a.selection.group.declaration h.key)
      a.selection.group.syntaxAtCall v a.atUse a.actuals
  shape : ResultShape env.context.types h s
  entry : Known (inputs a.actuals h.key) → Admits env.context.program h.key
    (startAt env.context a.atUse a.actuals h.key)

noncomputable def plan (env : Environment) (a : Call) (h : Callable.Header)
    (s : Fold.Storage) : Staging.Plan := by
  classical
  let cfg := env.config
  let c := env.context
  let u := a.demand
  let facts : Callable.Inputs :=
    ⟨u.inside cfg && decide (Known (inputs a.actuals h.key)) &&
      decide (inputTypes c.types h),u.target == c.host,portable u.constant s,s == .fixed⟩
  let g := Effects.graph env.native env.defs c.observed
  exact Staging.schedule cfg.mode cfg.debug true u.need (Callable.work g h facts)

-- Check the serialized answer before any runtime visit, even for a
-- potentially reached branch that eventually executes zero times.
def usable (u : Fold.Use) (s : Fold.Storage) (z : Host.End) :=
  if u.need == .statement then ∃ vs, z.reason = .returned vs
  else portable u.constant s ∧ ∃ x, ImageOf z x ∧ (s = .fixed → x.value.references = [])

inductive Outcome where
  | retain (h : Callable.Header)
  | reject (why : Cause)
  | diverge
  | publish (h : Callable.Header) (s : Fold.Storage) (reply : Host.End)

noncomputable def decideAt (env : Environment) (a : Call) (h : Callable.Header)
    (s : Fold.Storage) (choices : Nat → Nat) : Outcome := by
  classical
  let invalid := Outcome.reject ⟨"check","phase-run",a.atUse,[]⟩
  exact match plan env a h s with
    | .retain => .retain h
    | .reject | .omit => invalid
    | .execute d =>
      match Host.Process.result (hostJob env.context a.atUse a.actuals h.key choices) with
      | none => .diverge
      | some z =>
        if (Host.answer d z.reason).isNone then .reject (Host.jobCause a.atUse z.reason)
        else if usable a.demand s z then .publish h s z else invalid

-- 'choices' ranges over the ordinary source machine's choices, never
-- over candidate answers. Inactive sites do not make a request.
def decision (env : Environment) (a : Call) (choices : Nat → Nat) (out : Outcome) :=
  (Selection.rejects a.selection ∧
    out = .reject ⟨"check","fn-specialize",a.atUse,[]⟩) ∨
  ∃ h s, Selected env a h s ∧ out = decideAt env a h s choices

-- Carry the original result types and the whole static log forward.
-- One decision may have any number of visits. Retained calls still
-- evaluate their operands. Published results never re-evaluate them.
inductive Residual where
  | run (body : Control.Term Value)
  | deliver (visit : Heap → Heap → Published → Prop)

structure Reply where
  types : List Ground
  log : List PartC.Effect
  residual : Residual
  retained : Effects.Trace

abbrev Operand := Control.Term Value × Effects.Trace

def continuation (a : Call) (args : List Operand) : Outcome → Option Reply
  | .retain h => do
    let g := a.selection.group
    let v ← Ranking.candidate g h.key
    let frame ← prepare (g.declaration h.key) v.call
    let f := {frame with source := g.syntaxAtCall.printed}
    let extra ← extras f a.atUse h
    guard (f.args.length == args.length)
    let runtime := applyTo ((f.args.map Written.positions).zip (args.map Prod.fst))
      h.inputs.length extra (Control.Term.call h.key a.atUse)
    return ⟨h.signature.results,[],.run runtime,args.flatMap Prod.snd ++ [(a.atUse,.invoke h.key)]⟩
  | .publish h s z =>
    let erased := a.demand.need == .statement
    let costs := if a.demand.runtime then
        h.outputs.map fun y => (a.atUse,Effects.Step.copy y.type true)
      else []
    some ⟨if erased then [] else h.signature.results,z.effects,.deliver (Deliver a.demand s z),costs⟩
  | .reject _ | .diverge => none

-- A retained call and a materialization are alternatives at a single
-- use. A successful placement cannot override a host failure.
def resumes (env : Environment) (a : Call) (choices : Nat → Nat)
    (args : List Operand) (r : Reply) :=
  ∃ out, decision env a choices out ∧ continuation a args out = some r

end Production.Standard.General.Spec.Phases

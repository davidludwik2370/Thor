import P3GeneralSpecBranches

namespace Production.Standard.General.Spec.Calculus
open PartC Control Source Contexts Application
open Source.Sequence.Fold
set_option autoImplicit false

-- The children at a call are the original written producers after
-- the variadic projection. A trailing slice constructor, when present,
-- has its own operand derivations. A static argument is checked here
-- but has no runtime visit. A mixed pack retains just its dynamic slots.
structure InlineAt where
  binder : Site
  literal : Defaults.Literal
  holes : List Defaults.Hole

structure CallsAt where
  phase : Phases.Environment
  choices : Occurrence → Nat → Nat
  inlineAt : Callee → List InlineAt
  addressOf : Callee → Value
  decode : Value → Option Callee
  inverse : ∀ k, decode (addressOf k) = some k
  -- Shared image of constants. The slot observations below are
  -- witnesses constrained by the producer in staticSlots.
  store : Shared
  known : Occurrence → Nat → Option Value
  -- Native record representation of the returned pack.
  split : List Ground → Value → List Value
  single : ∀ t v, split [t] v = [v]
  arity : ∀ ts v, (split ts v).length = ts.length

def headAt (a : CallsAt) := a.phase.context.program.head

def defaultAt (m : Machine) (c : CallsAt) (d : Declaration) (v : Invocation)
    (directCall : Bool) (xs : List Child) (a : InlineAt) :=
  ∃ how, Defaults.atCall m.types c.phase.context.tags c.phase.context.program.permissions
    (headAt c) d directCall v (xs.map Child.raw) a.binder a.literal a.holes how ∧
    ∀ k, how = .demand k → d.defaults.lookup a.binder = some (c.addressOf k)

-- A type position supplies a token without consuming a value.
-- A runtime position can never manufacture a static argument. All
-- constants of a producer must come from one evaluation of that child
-- after the context's conversions. This is an observation of its
-- denotation. It adds no visit or effects to the program.
def slotValues (token : Ground → Value) : List Edge → List Value → Option (List (Option Value))
  | [],[] => some []
  | ⟨t,.typeArg,_⟩::es,vs => (some (token t) :: ·) <$> slotValues token es vs
  | ⟨_,.constant,_⟩::es,v::vs => (some v :: ·) <$> slotValues token es vs
  | _::es,_::vs => (none :: ·) <$> slotValues token es vs
  | _,_ => none

def staticSlots (m : Machine) (c : CallsAt) (x : Child) :=
  let tag := c.phase.context.tags.token
  let claimed := (List.range x.raw.length).map (c.known x.input.here)
  if x.edges.any (·.role == .constant) then
    ∃ vs after j, Runs c.phase.context.project (x.eval m [])
        (Production.Authority.enter c.store []) 1 [] (.normal vs) after j ∧
      slotValues tag x.edges vs = some claimed
  else claimed = x.edges.map fun e => if e.role == .typeArg then some (tag e.ty) else none

def observes (c : CallsAt) (x : Child) (arg : Argument) :=
  arg.values = (List.range x.raw.length).map (c.known x.input.here)

def hints (x : Child) (hs : List Inference.Operand) :=
  hs.length = x.raw.length ∧ ∀ z ∈ x.raw.zip hs,
    match z.1,z.2 with
    | .untyped _,.contextual => True
    | .typed t _,.typed s => s = t
    | .typed t .constant,.constant s => s = t
    | _,_ => False

def placement (m : Machine) (c : CallsAt) (d : Declaration) (v : Invocation)
    (isDirect : Bool) (xs : List Child) (gs : List Group) :=
  associate d v = some gs ∧ gs.length = xs.length ∧
    (∀ z ∈ xs.zip gs, observes c z.1 z.2.source) ∧
    (∀ a ∈ c.inlineAt d.original.key, defaultAt m c d v isDirect xs a)

-- After erasure the runtime values no longer include type operands.
-- Use the original indices when erasing constant actuals as well.
def dynamicSlots (d : Declaration) (g : Group) : List Bool :=
  g.original.filterMap fun j => do
    let f ← d.original.inputs[j]?
    if d.typeInputs.contains f.name then none else some (!d.staged f)

def retained (m : Machine) (d : Declaration) (gs : List Group) (xs : List Child)
    (e : Env) : List Phases.Operand :=
  (xs.zip gs).filterMap fun (x,g) =>
    let keep := dynamicSlots d g
    if !keep.contains true then none else
      some (.bind (x.eval m e) (fun vs =>
        if vs.length == keep.length then values ((keep.zip vs).filterMap fun (b,v) => if b then some v else none)
        else Choice.bad),x.meaning.effects)

def exposed (c : CallsAt) (ts : List Ground) : Published → List Value
  | .discarded => []
  | .value x => c.split ts x
  | .constant x | .operand x => c.split ts x.value

-- A nested host job observes the same constant bytes, including
-- reachable objects. Runtime publication instead names fresh storage.
def stored (c : CallsAt) : Published → Prop
  | .constant x | .operand x =>
      Complete c.store [x.value] ∧
      Staging.Publication.Captured (Production.Authority.enter c.store [x.value]) x
  | _ => True

-- Publication uses the actual heap at the instant of each visit. In
-- particular a constant and a runtime publication cannot be exchanged.
-- Both directions are needed: a term with no transitions is not enough.
def realizes (c : CallsAt) (ts : List Ground) (t : Code) : Phases.Residual → Prop
  | .run body => t = body
  | .deliver visit =>
    ∀ h n es r h' j, Runs c.phase.context.project t h n es r h' j ↔
      es = [] ∧ j = n ∧ ∃ p, visit h h' p ∧ stored c p ∧ r = .normal (exposed c ts p)

def selectedCall (m : Machine) (c : CallsAt) (i : Input) (a : Phases.Call)
    (h : Callable.Header) (v : Variadic.View) (gs : List Group) (xs : List Child) :=
  let g := a.selection.group
  let d := g.declaration h.key
  a.atUse = i.site ∧ a.actuals.store = c.store ∧ m.types = c.phase.native ∧
    Ranking.candidate g h.key = some v ∧ d.runtime = h ∧
    i.groups = [⟨.written d v.call,xs.length⟩] ∧ operands i xs ∧
    placement m c d v.call true xs gs ∧ xs.length = v.raw.length ∧
    (∀ z ∈ xs.zip v.raw, hints z.1 z.2) ∧
    ∃ s, Phases.Selected c.phase a h s

def siteRule (a : Phases.Call) : Rule :=
  match a.demand.demand with
  | .forced _ | .statement | .operand true => .extension "phase-run"
  | _ => .extension "call-site"

def called (xs : List Child) (ts : List Ground) (r : Eval) (cost : Effects.Trace)
    (log : List Effect) : Meaning :=
  {join xs r (List.replicate ts.length clear) with
    source := .call
    effects := cost
    compileTime := (xs.flatMap (·.meaning.compileTime)) ++ log}

def returnedTypes (a : Phases.Call) (ts : List Ground) :=
  ts.map fun t => Supply.typed t
    (if a.demand.constant || a.demand.intermediate then .constant else .value)

-- The target expression is saved first. Defaults and metadata use the
-- callback *interface*, whereas dispatch uses the saved value after
-- argument placement and before the call. A nil target is still checked
-- after evaluating the arguments.
def through (m : Machine) (c : CallsAt) (i : Input) (x : Child) (d : Declaration)
    (gs : List Group) (xs : List Child) (f : Sequence.Fold.Frame) (extra : List (Nat × Value))
    (targets : Option (List Callee)) : Meaning :=
  let run := fun e => Term.bind (x.eval m e) fun got =>
    let actuals := retained m d gs xs e
    applyTo ((f.args.map Written.positions).zip (actuals.map Prod.fst))
      d.runtime.inputs.length extra fun vs =>
        indirect d.runtime.pureFn (fun ys => ys.head?.bind c.decode)
          (values got) i.site [values vs]
  called (x::xs) d.runtime.signature.results run
    (x.meaning.effects ++ (retained m d gs xs []).flatMap Prod.snd ++ Effects.dispatch i.site targets) []

inductive ApplicationForm where
  | call (a : Phases.Call)
  | query (a : Phases.Call)
  | callback (d : Declaration) (v : Invocation)
  | reference (key : Callee)

def targetsAt (m : Machine) (c : CallsAt) (x : Child) (h : Callable.Header)
    (targets : Option (List Callee)) : Prop :=
  (∀ ks, targets = some ks → ∀ e store n es v after j,
    Runs c.phase.context.project (x.eval m e) store n es (.normal [v]) after j →
    ∀ k, c.decode v = some k → k ∈ ks) ∧
  (∀ ks, targets = some ks → ∀ k ∈ ks, ∃ actual, headAt c k = some actual ∧
    ParameterUse.Fits c.phase.context.program.permissions h.signature actual)

inductive ApplicationAt (m : Machine) (c : CallsAt) : Clause ApplicationForm where
  | call {i : Input} (a : Phases.Call) (h : Callable.Header) (v : Variadic.View)
      (gs : List Group) (xs : List Child) (out : Phases.Outcome) (r : Phases.Reply) (run : Eval) :
      i.here.rule = siteRule a → selectedCall m c i a h v gs xs →
      Phases.decision c.phase a (c.choices i.here) out →
      Phases.continuation a (retained m (a.selection.group.declaration h.key) gs xs []) out = some r →
      (∀ e, ∃ re, Phases.continuation a (retained m (a.selection.group.declaration h.key) gs xs e)
        out = some re ∧ realizes c r.types (run e) re.residual) →
      ApplicationAt m c (.call a) i xs (returnedTypes a r.types)
        (called xs r.types run r.retained r.log)
  | query {i : Input} (a : Phases.Call) (h : Callable.Header) (v : Variadic.View)
      (gs : List Group) (xs : List Child) (t : Ground) :
      i.here.rule = .extension "call-query" → selectedCall m c i a h v gs xs →
      Application.query h.outputs = some t →
      ApplicationAt m c (.query a) i xs [.typed t .typeArg] (join [] (fun _ => skip) [clear])
  | callback {i : Input} (t : Ground) (x : Child) (d : Declaration) (v : Invocation)
      (gs : List Group) (xs : List Child) (f : Sequence.Fold.Frame) (extra : List (Nat × Value))
      (targets : Option (List Callee)) :
      i.here.rule = .extension "fn-callback" →
      i.groups = [dataAt [t],⟨.written d v,xs.length⟩] → operands i (x::xs) →
      arrow m.types t = some d.runtime.signature → d.erased = [] →
      placement m c d v false xs gs → prepare d v = some f →
      f.args.length = xs.length → extras f i.site d.runtime = some extra →
      targetsAt m c x d.runtime targets →
      ApplicationAt m c (.callback d v) i (x::xs) (ordinary d.runtime.signature.results)
        (through m c i x d gs xs f extra targets)
  | reference {i : Input} (k : Callee) (h : Callable.Header) :
      i.here.rule = .inheritOdin .lookup → i.groups = [] → headAt c k = some h →
      ApplicationAt m c (.reference k) i [] [.typed h.signature.key .constant]
        (join [] (fun _ => values [c.addressOf k]) [clear])

end Production.Standard.General.Spec.Calculus

import P3GeneralSourcePath
import P3GeneralSourceStatic
import P3GeneralStatements

/- Select statements under the lexical environment of their own use.
   Resolve both arms before execution, even for a constant condition.
   Static when selection precedes that judgment. -/
namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
open Resolved.Core Control Equations
set_option autoImplicit false

-- Keep the selected header and the original identifier for each use.
-- This is source order, independent of the runtime argument permutation.
def Operand.targets : Operand → List Direct
  | .unwrap _ x xs => targets x ++ xs.flatMap targets
  | .directive _ _ x => targets x
  | .call c args => c :: args.flatMap targets
  | .dispatch _ c possible x args =>
    targets x ++ args.flatMap targets ++ possible.map fun h => {c with head := h}
  | .choice _ args _ | .series _ _ args | .compute _ _ args => args.flatMap targets
  | _ => []

def Operand.callView : Operand → Option Direct
  | .directive _ _ x => callView x
  | .dispatch _ c .. | .call c _ => some c
  | _ => none

-- Keep the destination of each written result in source order.
-- This extra information is only for static permission inference.
inductive Sink where
  | ignore
  | bind (key : Callee) (type : Ground) (writable : Bool)
  | auto (key : Callee) (writable : Bool)
  | replace (key : Callee)
  | result (index : Nat)
  | write
  | reference (binder : Option Callee)

structure Use where
  operand : Operand
  guards : List (Operand × Bool)
  sinks : List Sink
  atUse : Site
  transfers : List Layout.Transfer
  -- A call in a type still has to fit its interface. It contributes
  -- source references and conversion obligations but no execution.
  typeOnly : Bool
  -- A type alias can select a specialization without constructing a
  -- runtime operand or a synthetic call with missing actuals.
  request : Option Direct := none

namespace Body

-- A failure to form a value may need a compile-time result. Retain
-- the original lexical environment and the runtime uses to its left.
-- A suspended read is never a diagnostic or a successful elaboration.
structure Focus where
  env : Lexical
  roots : List Tree
  prior : List Use := []
  guards : List (Operand × Bool) := []

abbrev Stop := Cause ⊕ Focus
abbrev Attempt := ExceptT Stop Option

def preceding {α : Type} (uses : Unit → List Use) (read : Attempt α)
    (branch : Option (Operand × Bool) := none) : Attempt α :=
  ExceptT.mk <| match read.run with
    | some (.error (.inr w)) =>
      let earlier := w.prior.map fun u => {u with guards := branch.toList ++ u.guards}
      some (.error (.inr {w with prior := uses () ++ earlier, guards := branch.toList ++ w.guards}))
    | other => other

scoped instance : Alternative Attempt where
  failure := ExceptT.mk none
  orElse left right := ExceptT.mk (left.run <|> (right ()).run)

def rejectAt {α : Type} (p : Site) : Attempt α :=
  throw (Sum.inl (Cause.mk "check" "program-odin" p []) : Stop)

def resultOf {α : Type} (e : Attempt α) := e.run.bind Except.toOption

theorem finalError {α : Type} {e : Attempt α} {cause : Cause}
    (known : e.run = some (.error (.inl cause))) (fallback : Attempt α) :
    (e <|> fallback).run = some (.error (.inl cause)) ∧ resultOf e = none := by
  change (e.run <|> fallback.run) = some (.error (.inl cause)) ∧ _
  simp [resultOf,known,Except.toOption]

structure Context where
  src : Universe
  answers : Catalog.Answers
  cmd : Argv.Command
  unit : Frontend.Unit
  head : Linking.Head Ground

def Context.outputs (c : Context) : Wiring.Pack :=
  c.head.signature.results.map (fun t => (t,.value))

abbrev Plan (c : Context) := Operand.Bound (c.src.files.map Prod.fst) c.cmd

-- Retain control boundaries for mandatory checks. The flat list of
-- uses suffices for permission propagation but loses the order of
-- exits and pending cleanup. Leaves share the resolved operands.
inductive Actions where
  | unknown
  | value (atUse : Site) (x : Operand)
  | zero (types : List Ground)
  | discard (x : Actions)
  | block (site : Site) (steps : List Actions)
  | scope (site : Site) (slots : List (Callee × Ground)) (writable : Bool)
      (blank : List Bool) (cleanup : List Site) (annotation : Option (Option Ground))
      (init : List Actions) (body : Actions)
  | store (site : Site) (dst src : List Actions)
  | delay (task : Actions)
  | branch (site : Site) (test yes no : Actions)
  | loop (site : Site) (test body post : Actions)
  | exit (site : Site) (values : List Actions)

structure Piece (c : Context) where
  code : Plan c
  targets : List Direct
  stops : Bool := false
  later : Bool := false
  tests : List Static.Test := []
  uses : List Use := []
  actions : Actions := .unknown

variable {c : Context}

def node (c : Context) (t : Tree) (kind : Source.Rule) (args : List (Piece c))
    (f : List (Term Item) → Term Item) (stops := false) (later := false)
    (outputs : Wiring.Pack := []) (actions : Actions := .unknown) : Option (Piece c) := do
  let code ← Layout.compose [c.head.key] (site c.unit t) kind (args.map Piece.code) outputs
    (fun _ _ => f)
  return ⟨code,args.flatMap Piece.targets,stops,later,args.flatMap Piece.tests,args.flatMap Piece.uses,actions⟩

def readType (c : Context) (env : Lexical) :=
  Types.readScoped c.src c.answers c.unit env.frames env.atUse env.value

end Body

namespace Compile.Arguments

-- A position is a written operand, not a formal ordinal. A named
-- argument can be in different positions in different candidates.
def waiting (u : Frontend.Unit) (t : Tree) (args : Operand.Actuals)
    (receiver : Operand.Receiver) : Option (List Nat) := do
  let gs := match receiver with
    | .inl g => [g]
    | .inr hs => hs.filterMap Sum.getRight?
  let ps := args.map (·.2.info)
  let rows ← gs.mapM fun g => do
    let some placement := g.groups u t ps | return []
    g.waiting t ps placement
  return rows.flatten.eraseDups

-- 'valuePorts' is only the earlier readiness guard. Discharge it
-- locally for this one use. All positions, constraints, conversion
-- costs, defaults and erased parameters are still checked by prepare.
def discharged (g : Types.Scheme) := {g with valuePorts := []}

theorem sameCheck (g : Types.Scheme) (slots) :
    (discharged g).prepare slots = g.prepare slots := rfl

-- The declaration, lexical scope and operand occurrences are exactly
-- those used by the body reader. A type-only query never calls this
-- continuation. It can only use the information from type formation.
def operands (c : Body.Context) (env : Lexical) (t : Tree) (parts : Parts (Option Operand)) :
    Option (Operand.Receiver × Operand.Actuals) := do
  guard ((header t).kind == "Call")
  let receiver ← match ← Body.readType c env (← child t "callee") with
    | .generic g => some (Sum.inl g)
    | .mixed hs => some (Sum.inr hs)
    | _ => none
  let read := fun x => Types.formationAt c.src c.answers c.unit env.frames env.atUse env.value x fun p => do
    let (k,ty) ← env.types.find? (·.1.1 == p)
    guard (env.writable.contains k)
    return ty
  let args ← Operand.writtenAt c.src c.answers c.unit read t parts
  return (receiver,args)

-- A completed child contributes its typed value, with all references
-- still present for name, policy and specialization checks.
def substitute (arg : Operand.Actual) (x : Operand) (exact : Constant) : Operand.Actual :=
  let notes := x.targets.flatMap fun d =>
    StaticUse.mk d.atName d.head [] (some {d with headerNotes := []}) :: d.headerNotes
  {arg with info := .exact exact, term := some (.exact exact), notes := arg.notes ++ notes}

def choose (c : Body.Context) (t : Tree) (receiver : Operand.Receiver)
    (args : Operand.Actuals) : Option Operand := do
  let ready := match receiver with
    | .inl g => Sum.inl (discharged g)
    | .inr hs => Sum.inr (hs.map (Sum.map id discharged))
  let (d,terms) ← Operand.selectActuals c.src c.answers c.unit t args ready
  return .call d terms

-- A receipt says nothing about which overload to choose. Recheck the
-- positions against the original candidates and rerun the shared rule.
def replay (c : Body.Context) (env : Lexical) (t : Tree)
    (parts : Parts (Option Operand)) (images : ArgumentImages) : Option Operand := do
  let (receiver,args) ← operands c env t parts
  let ids ← waiting c.unit t args receiver
  guard (!ids.isEmpty && ids == images.map Prod.fst)
  let updated ← args.zipIdx.mapM fun ((p,arg),i) => do
    let some (some v) := images.lookup i | return (p,arg)
    let x ← arg.term
    guard (x.known == some (.native v.ty))
    return (p,substitute arg x (← ScalarInput.constant v))
  choose c t receiver updated

end Compile.Arguments

namespace Body

variable {c : Context}

def ordinary (c : Context) (env : Lexical) (t : Tree) (parts : Parts (Option Operand)) :
    Option Operand := do
  if (header t).kind == "Call" then
    if let some images := c.src.stagedArgs.lookup (c.head.key,site c.unit t) then
      return ← Compile.Arguments.replay c env t parts images
  Operand.fromScope c.head.pureFn env.types env.writable c.src c.answers c.unit env.frames env.value env.atUse t parts

def expressionAt (c : Context) (env : Lexical) (t : Tree) (ty : Option Ground) : Option Operand :=
  let read := fun inner parts =>
    if (header inner).kind == "Compound" && inner.span == t.span && ty.isSome then
      Operand.literal c.src c.answers c.unit env.frames env.value env.atUse inner parts ty
    else ordinary c env inner parts
  Switch.elaborate c.unit read t
    ⟨some c.head,env.deferred,env.jumps.leave,env.jumps.again⟩ <|>
    Operand.provider c.src c.answers c.unit env.frames (readType c env) t ty

def expression (c : Context) (env : Lexical) (t : Tree) := expressionAt c env t none

def place (c : Context) (p : Site) (x : Operand) (want : Wiring.Pack)
    (mask : List Bool := []) : Option (Piece c) := do
  let code ← Operand.staged [c.head.key] x mask (p,want)
  return ⟨code,x.targets,false,false,[],[⟨x,[],[],p,code.transfers,false,none⟩],.value p x⟩

def Piece.mark (x : Piece c) (sinks : List Sink) : Piece c :=
  {x with uses := x.uses.map fun u => {u with sinks}}

-- A single expression can supply several results. Match the same
-- partition used by distribute and preserve the position of discards.
def routeResults (xs : List (Piece c)) (sinks : List Sink) : List (Piece c) :=
  (xs.foldl (fun (tail,out) x =>
    let n := x.code.val.result.length
    (tail.drop n,x.mark (tail.take n)::out)) (sinks,[])).2.reverse

-- Consume a port for each returned value, not for each written term.
def distribute (c : Context) (env : Lexical) :
    List Tree → Wiring.Pack → List Bool → Option (List (Piece c))
  | [],[],[] => some []
  | [],_,_ => none
  | t::more,want,mask => do
    guard (mask.isEmpty || mask.length == want.length)
    let x ← expressionAt c env t (want.head?.map Prod.fst)
    guard (0 < x.width ∧ x.width ≤ want.length)
    let here ← place c (site c.unit t) x (want.take x.width) (mask.take x.width)
    return here :: (← distribute c env more (want.drop x.width) (mask.drop x.width))

def outputs (c : Context) (env : Lexical) (ts : List Tree) (want : Wiring.Pack) : Option (List (Piece c)) := do
  return routeResults (← distribute c env ts want [])
    (want.mapIdx fun i x => match x.1 with
      | .native "string" | .slice _ | .dynamic _ => .result i
      | ty => if Types.pointerBearing env.atUse ty then .result i else .ignore)

def result (c : Context) (env : Lexical) (t : Tree) : Option (Piece c) := do
  let xs ← group t "values"
  let implicitTail := xs.map ThorFrontParse.Tree.span == [t.span]
  guard (!implicitTail || c.head.pureFn)
  let tag := if implicitTail then Source.Rule.extension "fn-tail" else .inheritOdin .branch
  let terms ← outputs c env xs c.outputs
  node c t tag terms (returning (site c.unit t)) true
    (actions := .exit (site c.unit t) (terms.map Piece.actions))

def statement (c : Context) (env : Lexical) (t : Tree) : Option (Piece c) := do
  let x ← child t "expr"
  if let some test := Static.inScope c.src c.answers c.unit env x then
    let step ← node c t (.inheritOdin .operation) [] (fun _ => skip) (actions := .block (site c.unit t) [])
    return {step with tests := [test]}
  let op ← expression c env x
  let resultTypes ← match op with
    | .unwrap s .. => some s.result
    | .series ⟨_,.service op,_⟩ .. => some [(op.output,Wiring.Role.value)]
    | .series ⟨_,.buffer op,_⟩ .. => some (op.output.toList.map fun t => (t,Wiring.Role.value))
    | _ => op.callView.map Direct.output
  let call ← place c (site c.unit x) op resultTypes
  node c t (.inheritOdin .operation) [call] (fun ts => sequence (Control.ordered ts) skip)
    (actions := .discard call.actions)

def statements : List Bool → List (Term Item) → Term Item
  | [],[] => skip
  | true::ds,x::xs => .ensure (statements ds xs) (fun _ => x)
  | false::ds,x::xs => sequence x (statements ds xs)
  | _,_ => Resolved.malformed "statement partition"

def sequenceAt (c : Context) (t : Tree) (xs : List (Piece c)) :=
  node c t (.inheritOdin .operation) xs (statements (xs.map Piece.later)) (xs.any Piece.stops)
    (actions := .block (site c.unit t) (xs.map Piece.actions))

def condition (c : Context) (env : Lexical) (t : Tree) : Option (Piece c) := do
  let cond ← child t "cond"
  place c (site c.unit cond) (← expression c env cond) [(.native "bool",.value)]

-- Keep guard polarity for compile-time demand. Ordinary evaluation
-- still follows the original branch, including the test's effects.
def guarded (test : Operand) (take : Bool) (x : Piece c) : Piece c :=
  {x with uses := x.uses.map fun use =>
    {use with guards := (test,take) :: use.guards}}

def conditional (c : Context) (t : Tree) (test yes : Piece c) (no : Option (Piece c)) : Option (Piece c) := do
  guard (!yes.later && !no.any Piece.later)
  let [use] := test.uses | none
  let arms := guarded use.operand true yes :: no.toList.map (guarded use.operand false)
  node c t (.inheritOdin .branch) (test::arms) (fun
    | [x,y,z] => branch operations.truth x y z
    | [x,y] => branch operations.truth x y skip
    | _ => Resolved.malformed "conditional partition") (yes.stops && no.any Piece.stops)
    (actions := .branch (site c.unit t) test.actions yes.actions
      ((no.map Piece.actions).getD (.block (site c.unit t) [])))

end Body
end Production.Standard.General.Source.Raw

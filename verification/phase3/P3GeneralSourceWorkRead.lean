import P3GeneralSourceServices
import P3GeneralSourceGraph
import P3WorkerProofs

/- Worker calls are selected at their actual lexical uses. A callback
   supplies the very same table and procedure body as a direct call.
   Assemble the complete reachable subgraph before projecting permissions. -/
namespace Production.Standard.General.Source.Raw.Work
open PartC (Site Callee)
open Sequence.Fold Control Resolved.Core Equations
open ThorFrontParse (Tree)
set_option autoImplicit false

inductive Operation where
  | spawn | read | write | split | range | partition
  deriving DecidableEq

def operation : String → Option Operation
  | "spawn" => some .spawn
  | "read" => some .read
  | "write" => some .write
  | "split_write" => some .split
  | "write_range" => some .range
  | "partition" => some .partition
  | _ => none

def Operation.labels : Operation → List String
  | .split => ["xs","cut","action"]
  | .range => ["xs","lo","hi","action"]
  | .partition => ["xs","parts","action"]
  | _ => ["xs","action"]

def Operation.requiresSlice : Operation → Bool
  | .split | .range | .partition => true
  | _ => false

structure Handler (c : Body.Context) where
  site : Site
  key : Callee
  rows : Body.Rows c.src c.cmd

def callbackKey (c : Body.Context) (env : Lexical) (t : Tree) : Option Callee := do
  let .inr e ← binding c.src c.answers c.unit (Opt.ungroup t) env.frames | none
  let .target h ← env.atUse e.site | none
  return h.head.key

def checked (c : Body.Context) (k : Callee) (op : Operation) (ty : Ground)
    (rs : Body.Rows c.src c.cmd) : Option Unit := do
  let [r] := Body.choices rs k | none
  let fn := r.proc.head
  let [x] := fn.inputs | none
  guard (!fn.pureFn && fn.convention == "odin" && fn.outputs.isEmpty &&
    !x.param.variadic && x.param.supplied.isNone && x.param.type == ty)
  let fs ← Views.close (Views.propagate rs) (rs.flatMap Views.initial) (Views.capacity rs)
  let source := (x.binder,k.2)
  guard (!fs.contains (.free source) && (op != .read || !Views.needsWrite fs source x.param.permission))

def resolve (c : Body.Context) (env : Lexical) (t : Tree) (op : Operation)
    (ty : Ground) : Option (Handler c) := do
  let k ← callbackKey c env t
  let rs ← Body.assembleAt c.src c.answers c.cmd k
  checked c k op ty rs
  return ⟨site c.unit t,k,rs⟩

variable {c : Body.Context}

theorem callbackSource {env t op ty h}
    (ok : resolve c env t op ty = some h) :
    Body.assembleAt c.src c.answers c.cmd h.key = some h.rows ∧
      represents c.src c.answers (Body.bodies h.rows) h.key ∧ h.site = site c.unit t := by
  simp only [resolve,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,graph,_,_,rfl⟩ := ok
  exact ⟨graph,Body.linkedAt graph List.mem_cons_self,rfl⟩

-- A statically resolved procedure name contributes a value at its
-- written position. Named delivery may move that value after evaluation.
structure Request (c : Body.Context) where
  site : Site
  op : Operation
  payload : Ground
  action : Handler c
  positions : List Nat
  written : List (Option (Body.Piece c))

def request (c : Body.Context) (env : Lexical) (t : Tree) : Option (Request c) := do
  let op ← operation (← Service.memberName c env t .workers)
  let a ← Service.associate c.unit t op.labels
  let xs::tail ← Service.arrange a.positions a.args | none
  let data ← Body.expression c env xs
  let [ty] ← data.inferred | none
  if op.requiresSlice then
    let .slice _ := ty | none
    pure ()
  let handler ← resolve c env (← tail.getLast?) op ty
  let terms ← (a.args.zip a.positions).mapM fun (arg,j) => do
    if j == 0 then return some (← Body.place c (site c.unit arg) data [(ty,.value)])
    if j+1 == op.labels.length then return none
    let x ← Body.expression c env arg
    if op == .range then guard (x.scalar.bind Constant.integer?).isSome
    return some (← Body.place c (site c.unit arg) x [(.native "int",.value)])
  return ⟨site c.unit t,op,ty,handler,a.positions,terms⟩

def arguments (r : Request c) (env : Layout.Activation Item) : Term Item :=
  Control.ordered (r.written.map fun
    | some x => Layout.instantiate x.code env
    | none => values [.callback (some r.action.key)])

def Handler.project (a : Handler c) := Body.executableBody a.rows a.key

end Production.Standard.General.Source.Raw.Work

import P3GeneralMixedMachine
import P3GeneralProductMachine

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Packs
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- The row parser is responsible for main and row helpers. Every other
-- declaration has the same body, result places and contract as an
-- ordinary procedure called from a product expression.
abbrev Units := List (String × Products.UnitDef)

def units (hs : Surface.Table) : Option Units := do
  let us ← hs.mapM fun (name,h) => do
    guard (name != "main")
    return (name,← Products.readUnit hs name h)
  let ds := [us.map (·.2.decl)]
  guard ((us.map (·.2.ports.callee)).Nodup && (us.map Prod.fst).Nodup &&
    Surface.policies hs ds && Core.Helpers.check ds && ds.flatten.all (Products.typedBody ds))
  return us

-- Resolve by the declared result component, even when the clauses
-- appear in a different order. Rows receive slice headers only.
def receiver (args : List Actual) (spec : Contracts.Summary)
    (r : Products.Leaf) (k : Site) : Option Recipient := do
  guard (r.column.slice && r.column.path.isEmpty)
  let clauses := spec.returns.filter (·.result == r.label)
  match ← attachment args clauses k with
  | .owner name => return ⟨name,none⟩
  | .view name xs => return ⟨name,some xs⟩
  | _ => none

def destinations (d : Products.Ports) (args : List Actual)
    (keys : List Site) : Option (List Recipient) := do
  guard (!keys.isEmpty && keys.length == d.results.length && keys.length == d.outputs.length &&
    keys.length == d.summary.returns.length && decide keys.Nodup && d.summary.demands.all
      fun x => x.clause.test.isNone)
  (d.outputs.zip keys).mapM fun (leaf,key) => receiver args d.summary leaf key

def readArgs (s : Caller.Scope) (u : Products.UnitDef) (g : Standard.Calls.Node) :
    Option (List Operand) := do
  let args := Standard.Calls.arguments g.body
  let fs := u.decl.head.inputs
  guard (args.length == fs.length && decide (fs.map (·.binder)).Nodup)
  let xs ← (fs.zip args).mapM fun (f,ts) => do
    parseOperand s u.ports.summary (← Replay.parameter f) ts
  guard (u.ports.summary.demands.length == (xs.filterMap Operand.storage).length)
  return xs

def destinationNodes (line : Surface.Terms) :
    Option (List Standard.Calls.Node × Surface.Terms × Option Site) := do
  if let [ns,dot,fn,args] := line then
    if ns.text == "fmt" && dot.text == "." && fn.text == "println" && args.text == "(" then
      return ([],args.body,some (← Standard.Calls.region line))
  if let [lhs,eq::rhs] := Standard.Calls.split ":" line then
    guard (eq.text == "=")
    let names ← (Standard.Calls.arguments lhs).mapM fun ts => do
      let [x] := ts | none
      guard x.id
      return x
    guard (!names.isEmpty)
    return (names,rhs,none)
  return ([],line,none)

def invocationAt (us : Units) (s : Caller.Scope) (line : Surface.Terms) :
    Option (Invocation × Caller.Scope) := do
  let (names,terms,printing) ← destinationNodes line
  let [name,g] := terms | none
  guard (name.id && g.text == "(" && (s.locals.lookup name.text).isNone &&
    (printing.isNone || (s.fmt && (s.locals.lookup "fmt").isNone)))
  let u ← us.lookup name.text
  let p ← Standard.Calls.region terms
  let xs ← readArgs s u g
  let actual := xs.filterMap Operand.storage
  let d := u.ports
  if !names.isEmpty && d.outputs.any (·.column.slice) then
    let slots ← destinations d actual (names.map (·.site))
    let next ← names.foldlM (fun (ctx : Caller.Scope) x => ctx.declare x .slice) s
    return (⟨p,d.callee,xs,none,some (.bundle slots)⟩,next)
  guard (names.length ≤ 1)
  let rs ← u.decl.head.outputs.mapM fun r => do
    return General.Result.mk (← Replay.ground r.type) r.binder
  let dest ← destination d.summary actual rs p (names.head?.map (·.site)) printing
  let next ← match names with
    | [] => pure s
    | [key] => do
      let some (.flag ..) := dest | none
      s.declare key .flag
    | _ => none
  return (⟨p,d.callee,xs,printing,dest⟩,next)

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Packs

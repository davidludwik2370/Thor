import P3DriverRoute
import P3Missing

/- Recover causes from import rows in the actual parser packets. The
   reference instead reads raw token groups through Packages.dependency.
   A packet without an attributable import never justifies a report.
   Keep all other early refusals in the unbound part of the reader. -/
namespace Production.Load.Bound
open PartC Physical
open ThorShipReads (World run capture)
open ThorFrontDiscovery (Image Entry)
set_option autoImplicit false

def packageRows (lib : Imports.Library) (img : ThorFrontDiscovery.Image) (e : Entry) :
    Option (List Standard.Packages.Missing.Origin) := do
  let some u ← Frontend.select img e | return []
  let t ← Frontend.packet u false
  let rows := t.input.raw.filter (fun r => r.kind == "Import")
  let entries ← rows.mapM fun r => do
    let dep ← Imports.resolve lib img.collections e.dir (← Literal.unquote r.op)
    match dep with
    | .sdk _ _ => return none
    | .project (.package path _) =>
      guard (r.span.1 < r.span.2 && r.span.2 ≤ e.raw.length)
      return some (path,(Origins.key e.dir e.name,r.span))
    | .project (.single _ _) => none
  return entries.reduceOption

def importsAt (p : Platform) (src : Origins.Prepared) (q : Walk) :
    Option (List Standard.Packages.Missing.Origin) := do
  guard (!q.pending.isEmpty)
  let img ← Imports.setup ⟨src.command.action,p.host,src.command.flagsForSelection,
      (src.settings p).collections,[]⟩
  let rows ← q.sources.mapM (packageRows (Imports.library p src.root) img)
  return rows.flatten

open Standard.Packages in
def early (other : Early) : Early := fun p src problem =>
  match problem with
  | .options => other p src problem
  | .incomplete q =>
    match importsAt p src q with
    | none => other p src problem
    | some edges =>
      ThorShipReads.bind (Missing.first edges) fun
        | some e => .done (some (Missing.cause e,[]))
        | none => other p src problem

def withImports (rules : Locals.Rules) : Locals.Rules :=
  {rules with failure := early rules.failure}

open Standard.Packages in
theorem negative {p src q edges w e}
    (rows : importsAt p src q = some edges)
    (observed : run w (Missing.first edges) = some (some e)) (other : Early) :
    run w (early other p src (.incomplete q)) = some (some (Missing.cause e,[])) := by
  simp [early,rows,ThorShipReads.chain,observed,run]

open Standard.Packages in
theorem present {p src q edges w} (rows : importsAt p src q = some edges)
    (ok : ∀ e ∈ edges, Missing.Found w e) (other : Early) :
    run w (early other p src (.incomplete q)) = run w (other p src (.incomplete q)) := by
  simp [early,rows,ThorShipReads.chain,Missing.complete.mpr ok]

open Standard.Packages in
theorem unavailable {p src q edges w}
    (rows : importsAt p src q = some edges)
    (no : run w (Missing.first edges) = none) (other : Early) :
    run w (early other p src (.incomplete q)) = none := by
  simp [early,rows,ThorShipReads.chain,no]

end Production.Load.Bound

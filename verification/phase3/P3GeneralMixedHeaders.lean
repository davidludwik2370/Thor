import P3GeneralTraceDuties
import P3GeneralTraceRowSource

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

-- Both header readers see the same source file and must agree on
-- every declaration, even an uncalled one. A row helper cannot be
-- selected by a failed body check of a flat procedure (or vice versa).
structure Headers where
  lists : Caller.Helpers
  slices : Surface.Table
  main : Surface.Header
  fmt : Bool

def label (x : Surface.Row) : Option (String × Site) := do
  let n::_ := x.terms | none
  return (n.text,n.site)

def headers (host : Platform) (req : Production.Origins.Prepared) : Option Headers := do
  guard (Production.Standard.Reference.plain host req.command)
  let [e] := req.entries | none
  let [page] ← Surface.checkedPages host req | none
  let f ← Packages.page (Packages.context host req) e
  guard (f.name == "main" && e.name.endsWith ".thor" && f.imports.isEmpty &&
    f.services.isEmpty && f.intrinsic.isNone && page.promises.isEmpty)
  let names := f.declarations.map Prod.fst
  guard (names.Nodup && !names.any (["append","len","make","delete","fmt","true","false"].contains ·))
  guard (f.declarations.all (fun d => d.2.callable) &&
    page.rows.all (fun r => r.noAlloc.isNone && r.raw == e.raw && Surface.callable r))
  let keys ← page.rows.mapM label
  guard (keys == f.declarations.map fun d => (d.1,d.2.atName))
  let lists := f.declarations.filterMap fun (sym,d) =>
    if sym == "main" then none else (Contracts.Rows.read f.weight d).map fun proc => (sym,proc)
  guard (lists.all fun (_,p) => !(p.parameters ++ p.env.returning.toList).contains "append")
  let [] ← Caller.inspect lists | none
  let keep := page.rows.filter fun r => !(label r).any (fun pair => (lists.lookup pair.1).isSome)
  let raw ← Surface.assembleHeaders host [keep] {} []
  let hs ← Surface.callingConvention host.host raw
  let root ← hs.lookup "main"
  guard (root.head.inputs.isEmpty && root.head.outputs.isEmpty && root.contract.isNone &&
    !root.head.pureFn && root.variables.isEmpty && root.staged.isEmpty)
  return ⟨lists,hs.filter (·.1 != "main"),root,f.fmt⟩

structure Library where
  declarations : List (String × Replay.UnitDef)
  -- The same suspended-caller machine can use another resolved library.
  -- The ordinary reader below supplies no additional bodies.
  additional : Callee → Option (Body Datum)

def link (table : Surface.Table) : Option Library := do
  let ds ← Surface.files table
  guard (Surface.policies table ds && Core.Helpers.check ds && ds.flatten.all (Core.shapeCheck ds))
  let env ← Surface.Ownership.link table ds
  guard (env.all (Surface.Ownership.verifies env ·.2))
  let entries ← ds.flatten.zipIdx.mapM fun pair => do
    let u ← Replay.linkOne env pair
    let spec ← env.lookup (toString pair.2)
    return (spec.func.head.symbol,u)
  guard (entries.map Prod.fst).Nodup
  return ⟨entries,fun _ => none⟩

end Production.Standard.General.History.SourcePlace.Calls.Mixed

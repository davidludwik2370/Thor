import P3GeneralBundleSyntax
import P3GeneralMixedMeasure
import P3GeneralProductHistory

namespace Production.Standard.General.History.SourcePlace.Calls.Mixed.Packs
open PartC Control Lifetime Resolved General.Reference
open Contracts.Rows
set_option autoImplicit false

structure Group where
  helpers : Units
  root : Callee
  plans : List Plan

def Group.callees (g : Group) : Products.Program := ⟨g.helpers.map Prod.snd,g.root⟩

def catalog (us : Units) (root : Callee) : Library :=
  ⟨[],(Products.project ⟨us.map Prod.snd,root⟩).table⟩

def Group.runtime (g : Group) : Program := ⟨catalog g.helpers g.root,g.plans⟩

-- Only the row helper needs the special Boolean outcome notation.
-- Preserve all result components of the other procedures unchanged.
def rowHelper (r : Surface.Row) : Option (String × Contracts.Rows.Procedure) := do
  let form ← r.contract
  let (raw,flag) ← Contracts.normalized r.terms
  let (key,d) ← Packages.index "main" raw
  let p ← Contracts.Rows.read r.weight {d with clauses := some form,outcome := flag}
  return (key,p)

def declarations (host : Platform) (req : Production.Origins.Prepared) : Option Headers := do
  guard (Production.Standard.Reference.plain host req.command)
  let [e] := req.entries | none
  let [page] ← Surface.checkedPages host req | none
  let (uses,_,_) ← Surface.fileParts (Origins.key e.dir e.name) e.raw
  let deps ← uses.mapM (Packages.dependency (Packages.context host req) e.dir)
  guard (e.name.endsWith ".thor" && page.promises.isEmpty && deps.length ≤ 1 &&
    deps.all fun x => match x with | .format => true | _ => false)
  let names := (← page.rows.mapM label).map Prod.fst
  guard (names.Nodup && !names.any (["append","len","make","delete","fmt","true","false"].contains ·))
  guard (page.rows.all fun r => r.noAlloc.isNone && r.raw == e.raw && Surface.callable r)
  let lists := page.rows.filterMap rowHelper
  guard (lists.all fun (_,p) => !(p.parameters ++ p.env.returning.toList).contains "append")
  let [] ← Caller.inspect lists | none
  let keep := page.rows.filter fun r => !(label r).any (fun pair => (lists.lookup pair.1).isSome)
  let raw ← Surface.assembleHeaders host [keep] {} []
  let hs ← Surface.callingConvention host.host raw
  let root ← hs.lookup "main"
  guard (root.head.inputs.isEmpty && root.head.outputs.isEmpty && root.contract.isNone &&
    !root.head.pureFn && root.variables.isEmpty && root.staged.isEmpty)
  return ⟨lists,hs.filter (·.1 != "main"),root,!deps.isEmpty⟩

def decode (host : Platform) (req : Production.Origins.Prepared) : Option Group := do
  let hs ← declarations host req
  let us ← units hs.slices
  let root := hs.main
  let code ← parseWith (catalog us root.head.key) (invocationAt us)
    root.weight ⟨hs.lists,[],hs.fmt⟩ (Contracts.Rows.lines root.body)
  let branches ← (expand root.weight code {}).toOption
  guard (!branches.isEmpty && branches.all (·.env.pending.isEmpty))
  return ⟨us,root.head.key,assemble (← branches.mapM plan)⟩

theorem selected {g : Group} {key u} (ok : Products.choose g.callees key = some u) :
    u ∈ g.callees.units ∧ u.ports.callee = key ∧
    (∀ v ∈ g.callees.units, v.ports.callee = key → v = u) ∧
    g.runtime.lib.project.table key = some (Products.body g.callees u) := by
  obtain ⟨found,same,only⟩ := Products.unique ok
  refine ⟨found,same,only,?_⟩
  change (Products.choose g.callees key).map (Products.body g.callees) = _
  rw [ok]
  rfl

-- The number of results and their contracts can vary. Each delivery is
-- computed in the same pre-binding state. Only owners incur a charge.
theorem together {s slots vs t charge}
    (ok : bundle s slots vs = some (t,charge)) :
    slots.length = vs.length ∧
    ∃ rows : List Delivery, rows.length = slots.length ∧
      (∀ i : Nat, (slots.zip vs)[i]?.bind (fun z => supply s z.1 z.2) = rows[i]?) ∧
      (rows.map Delivery.key).Nodup ∧
      (charge.map fun a => Production.origin a.2.base).Nodup ∧
      t = install s rows ∧ charge = gains rows := by
  obtain ⟨_,arity,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨rows,matchAll,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,keys,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,unique,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  obtain ⟨count,each⟩ := Origins.position matchAll
  have same : slots.length = vs.length := by
    simp [guard,failure] at arity
    exact arity.2
  refine ⟨same,rows,?_,each,?_,?_,rfl,rfl⟩
  · simpa [List.length_zip,same] using count.symm
  · simpa [guard,failure] using keys
  · simpa [guard,failure] using unique

end Production.Standard.General.History.SourcePlace.Calls.Mixed.Packs

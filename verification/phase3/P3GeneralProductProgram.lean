import P3GeneralProductExchange

namespace Production.Standard.General.History.SourcePlace.Calls.Products
open PartC Control Lifetime Resolved General.Reference
open Contracts (Component Summary Demand Promise)
set_option autoImplicit false

-- A named result denotes a writable local in the callee's activation.
-- Its binding key is also the one used by Surface.exit for a bare
-- return. Keep the output type even before it has a nonzero value.
def outputLocals (h : Linking.Head Core.Abi) : Surface.Locals :=
  h.outputs.filterMap fun r => r.binder.map fun (name,p) =>
    (name,⟨(p,[]),.cell r.type,false⟩)

def coreBody (hs : Surface.Table) (h : Surface.Header) : Option Core.Decl := do
  let head := h.instantiated h.head.key
  let slots := outputLocals head
  if slots.isEmpty then return ← Surface.declaration hs h
  let inputs : Surface.Locals := head.inputs.map fun f =>
    (f.name,⟨(f.binder,head.key.2),.value f.param.type,true⟩)
  guard (slots.length == head.outputs.length && decide ((slots ++ inputs).map Prod.fst).Nodup)
  let net := Surface.Lexical.roots hs
  let scope : Surface.Scope := ⟨hs,{h with head},slots ++ inputs,[],none,none,none,[],
    Surface.localStage hs net,false,[]⟩
  let group ← Surface.Lexical.openGroup Surface.addConstant scope (Standard.Choice.statements h.body)
  guard group.children.isEmpty
  return ⟨head,← Surface.block group.scope h.weight true group.statements⟩

-- Stage the same type judgment as Core.shapeCheck with exactly the
-- additional result slots in scope, including for unexecuted arms.
def typedBody (ds : Core.Files) (d : Core.Decl) : Bool :=
  let c := Core.layout d.head
  let names := (outputLocals d.head).map (fun (_,v) => (v.key,v.kind)) ++ c.names
  decide (names.map Prod.fst).Nodup &&
    match Formation.infer (Core.schema ds) {c with names} d.body with
    | some .exits => true
    | some (.normal []) => c.results.isEmpty
    | _ => false

structure UnitDef where
  ports : Ports
  decl : Core.Decl

structure Program where
  units : List UnitDef
  root : Callee

def readUnit (hs : Surface.Table) (symbol : String) (h : Surface.Header) : Option UnitDef := do
  guard (h.symbol == symbol && h.variables.isEmpty && h.staged.isEmpty &&
    h.promoted.isEmpty && h.computed.isEmpty && h.queryRoots.isEmpty &&
    h.globals.isEmpty && h.noAlloc.isNone && !Surface.Ownership.hasRunDirective h.weight h.body)
  let d ← coreBody hs h
  guard (d.head.key == h.head.key)
  let ports ← if symbol == "main" then do
      guard (h.contract.isNone && h.head.inputs.isEmpty && h.head.outputs.isEmpty)
      pure (Ports.mk d.head.key h.catalogue [] [] [] [] ⟨[],[]⟩)
    else derive h
  return ⟨ports,d⟩

def program (host : Platform) (req : Production.Origins.Prepared) : Option Program := do
  guard (Production.Standard.Reference.plain host req.command)
  let first ← req.entries.head?
  guard (req.entries.all (fun e => e.dir == first.dir))
  let hs ← Surface.callingConvention host.host (← Surface.table host req)
  let main ← hs.lookup "main"
  let us ← hs.mapM fun (name,h) => readUnit hs name h
  guard ((us.map (·.ports.callee)).Nodup)
  let ds := [us.map (·.decl)]
  guard (Surface.policies hs ds && Core.Helpers.check ds && ds.flatten.all (typedBody ds))
  return ⟨us,main.head.key⟩

def choose (p : Program) (key : Callee) : Option UnitDef := do
  let [u] := p.units.filter (·.ports.callee == key) | none
  return u

theorem unique {p key u} (ok : choose p key = some u) :
    u ∈ p.units ∧ u.ports.callee = key ∧ ∀ v ∈ p.units, v.ports.callee = key → v = u := by
  unfold choose at ok
  split at ok <;> try contradiction
  rename_i v found
  cases ok
  have only (w : UnitDef) : w ∈ p.units ∧ w.ports.callee = key ↔ w = u := by
    simpa using (show w ∈ p.units.filter (·.ports.callee == key) ↔ w = u by
      rw [found,List.mem_singleton])
  obtain ⟨a,b⟩ := (only u).mpr rfl
  exact ⟨a,b,fun w mem same => (only w).mp ⟨mem,same⟩⟩

end Production.Standard.General.History.SourcePlace.Calls.Products

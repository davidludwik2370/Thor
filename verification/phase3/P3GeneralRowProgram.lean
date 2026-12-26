import P3GeneralRowCaller

namespace Production.Standard.General.Reference.Surface.Ownership.Batch
open PartC Resolved.Core Contracts Contracts.Rows
set_option autoImplicit false

-- Select once, before checking either the bodies or their callers.
-- A failed flat check is never a reason to try a different meaning.
def selected (hs : Surface.Table) : Bool :=
  hs.any fun (_,h) => h.head.inputs.any fun f =>
    match f.param.type with | .rows .. => true | _ => false

def environment (h : Header) : Option Contracts.Rows.Environment := do
  let mut rows : List Component := []
  let mut flags := []
  for f in h.head.inputs do
    guard (f.param.permission == .inferred && f.param.supplied.isNone)
    match f.param.type with
    | .rows 0 false => rows := ⟨f.name,f.binder,Contracts.Shape.rows⟩::rows
    | .base .bool => flags := (f.name,f.binder)::flags
    | _ => return ← none
  let result ← match h.head.outputs with
    | [] => some none
    | [r] => do
      guard (r.type == .base .bool)
      let some (name,_) := r.binder | none
      pure (some name)
    | _ => none
  return ⟨rows.reverse,flags.reverse,result⟩

-- The promise and the body are independent. Resolve demands using
-- parameter identities. Compute possible exits from the source terms.
def helper (h : Header) : Option Procedure := do
  let a ← h.contract
  let env ← environment h
  let spec ← Contracts.resolve ⟨env.storage,[],env.returning⟩ a.terms
  guard (!spec.demands.isEmpty && spec.demands.all fun d =>
    d.input.shape == .rows && d.destination.isNone &&
      (d.clause.kind == .drain || d.clause.kind == .consume))
  let code ← Contracts.Rows.body h.weight env (lines h.body)
  return ⟨env,h.head.inputs.map (·.name),spec.demands,code,a.site,h.weight⟩

-- Exclude implicit arguments and specialization until this projection
-- has their transfer rules. A shadowed built-in must not become a
-- row action. Match every declaration key, formal and result.
def compatible (h : Header) (d : Decl) : Bool :=
  h.head.key == d.head.key && h.head.key.2.isEmpty && !h.head.pureFn && !d.head.pureFn &&
    h.fills.isEmpty && h.staged.isEmpty && h.variables.isEmpty && h.promoted.isEmpty &&
    h.computed.isEmpty && h.queryRoots.isEmpty && !hasRunDirective h.weight h.body &&
    !["delete","append","len","make","fmt","true","false"].contains h.symbol &&
    h.head.inputs.map (fun f => (f.name,f.binder,f.param)) ==
      d.head.inputs.map (fun f => (f.name,f.binder,f.param)) &&
    h.head.outputs.map (fun r => (r.type,r.binder)) ==
      d.head.outputs.map (fun r => (r.type,r.binder))

structure Unit where
  root : Header
  helpers : Caller.Helpers

def project (hs : Surface.Table) (ds : Files) : Option Unit := do
  let all := ds.flatten
  guard ((hs.map Prod.fst).Nodup && (hs.map (·.2.head.key)).Nodup &&
    (all.map (·.head.key)).Nodup && hs.length == all.length)
  guard (hs.all fun (k,h) => k == h.symbol && all.any (compatible h))
  let root ← hs.lookup "main"
  guard (root.head.inputs.isEmpty && root.head.outputs.isEmpty && root.contract.isNone)
  let helpers ← (hs.filter (·.1 != "main")).mapM fun (k,h) => do
    return (k,← helper h)
  return ⟨root,helpers⟩

def review : Caller.Helpers → Check _root_.Unit
  | [] => .ok ()
  | (_,p)::more => do
    match ← obtain? (Contracts.Rows.audit p) with
    | [] => review more
    | issue::_ => .error (some issue)

def audit (u : Unit) : Check (List Caller.Frame) := do
  review u.helpers
  checkedCaller u.root u.helpers

def accepts (hs : Surface.Table) (ds : Files) : Bool :=
  (project hs ds).any fun u => (audit u).toOption.isSome

end Production.Standard.General.Reference.Surface.Ownership.Batch

namespace Production.Standard.General.Reference.Surface.Ownership

def valid (hs : Surface.Table) (ds : Resolved.Core.Files) : Bool :=
  if required hs && Batch.selected hs then Batch.accepts hs ds else accepts hs ds

end Production.Standard.General.Reference.Surface.Ownership

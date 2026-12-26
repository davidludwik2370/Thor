import P3GeneralContractProjection

namespace Production.Standard.General.Reference.Surface.Ownership
open PartC Resolved.Core
set_option autoImplicit false

-- Preserve declaration and formal identities. This projection only
-- applies when all references in the signature are flat integer slices.
def abi : Abi → Option Calls.Ty
  | .base .int => some .int
  | .base .bool => some .bool
  | .base .slice | .protectedSlice => some .slice
  | _ => none

def parameters (fs : List (Linking.Formal Abi)) : Option Calls.Env :=
  fs.mapM fun f => do
    let mode := if f.param.type == .protectedSlice then Calls.Permission.readOnly else f.param.permission
    return (f.name,⟨← abi f.param.type,f.binder,true,mode,none,false⟩)

-- Scan directive pairs inside every group. A binder or selector called
-- run is an ordinary identifier and does not trigger host evaluation.
def hasRunDirective : Nat → List Calls.Node → Bool
  | 0,_ => true
  | n+1,nodes =>
    (nodes.zip (nodes.drop 1)).any (fun (x,y) =>
      x.text == "#" && y.text == "run" && x.site.2.2 == y.site.2.1) ||
    nodes.any fun x => !x.body.isEmpty && hasRunDirective n x.body

def shape (h : Header) (d : Decl) : Option Calls.Header := do
  guard (h.head.key.1 == d.head.key.1 && !d.head.pureFn && h.variables.isEmpty && h.staged.isEmpty)
  -- Package evaluation and compile-time calls can have obligations
  -- outside this runtime tree. Do not silently erase those edges.
  guard (h.computed.isEmpty && h.queryRoots.isEmpty &&
    !hasRunDirective h.weight h.body)
  guard (h.head.inputs.map (·.binder) == d.head.inputs.map (·.binder))
  let site := d.head.key.1
  let params ← parameters d.head.inputs
  let result ← match d.head.outputs with
    | [] => some none
    | [r] => do pure (some (← abi r.type))
    | _ => none
  let block := (Calls.region h.body).getD site
  return {symbol := h.symbol,decl := site,extent := block,params,result,pureFn := false,fmt := false,body := h.body,weight := h.weight,resultAt := block}

def flag (d : Decl) : Option (String × Site) :=
  match d.head.outputs with
  | [r] => if r.type == .base .bool then r.binder else none
  | _ => none

-- Resolve the written contract first. Then intersect the permitted
-- effects with the selected formal's access mode. A .write borrow
-- permits mutation but does not require one. A protected instance
-- has only read access. Never weaken a linear or transfer obligation.
def allowedDemand (h : Calls.Header) (d : Contracts.Demand) : Contracts.Demand :=
  if d.clause.kind == .write && h.params.any (fun x =>
      x.2.atName == d.input.binder && x.2.permission == .readOnly) then
    {d with clause := {d.clause with kind := .read}}
  else d

def permissions (h : Calls.Header) (s : Contracts.Summary) : Contracts.Summary :=
  {s with demands := s.demands.map (allowedDemand h)}

def projectBody (names : Targets) (h : Header) (d : Decl) : Option Contracts.Spec := do
  let formal ← shape h d
  let outcome := flag d
  let code ← effects ⟨names,outcome.map Prod.snd,d.head.key,[]⟩ formal.extent d.body
  let locked := (readOnlyOperand :: protectedSlots d.body).map (fun k => (k,[k]))
  let f : Calls.Function := ⟨formal,code,[],false,locked,[]⟩
  let some a := h.contract | return ⟨f,none,formal.extent,formal.extent⟩
  let s ← Contracts.resolve (Contracts.interface formal (outcome.map Prod.fst)) a.terms
  let effective := permissions formal s
  guard (effective.demands.all fun req =>
    formal.params.any fun (_,arg) => arg.atName == req.input.binder &&
      (arg.permission != .readOnly || req.clause.kind == .read))
  return ⟨f,some effective,formal.extent,a.site⟩

def anchored (f : Contracts.Spec) : Bool :=
  f.contract.isSome || (f.func.head.result != some .slice &&
    !f.func.head.params.any (·.2.ty == .slice))

-- Resolve all declarations, including procedures not demanded by main.
-- A fresh root omitted by specialization or an unmatched local body
-- keeps this reading open. Each forwarding pass binds a new summary.
def link (hs : Table) (ds : Files) : Option Contracts.Table := do
  let ds := ds.flatten
  guard ((hs.map (·.2.head.key.1)).Nodup && (ds.map (·.head.key)).Nodup)
  guard (hs.all fun (k,h) => k == h.symbol && ds.any fun d => d.head.key == h.head.key)
  -- Intern complete keys, never just a procedure spelling or offset.
  let names := ds.zipIdx.map fun (d,i) => (d.head.key,toString i)
  guard (names.map Prod.snd).Nodup
  let table ← ds.mapM fun d => do
    let key ← names.lookup d.head.key
    let (_,h) ← hs.find? (fun row => row.2.head.key.1 == d.head.key.1)
    return (key,← projectBody names h d)
  let (known,unbound) := table.partition (anchored ·.2)
  let all ← Contracts.complete known unbound unbound.length
  -- Inference supplies only a missing summary. Keep the original
  -- projected body, and never overwrite an explicit contract.
  table.mapM fun (key,f) => do
    if anchored f then return (key,f)
    let some s := (← all.lookup key).contract | none
    return (key,{f with contract := some s})

def verifies (env : Contracts.Table) (spec : Contracts.Spec) : Bool :=
  match Contracts.verify env spec with
  | .ok _ => true
  | .error _ => false

def required (hs : Table) : Bool := hs.any (·.2.contract.isSome)

def accepts (hs : Table) (ds : Files) : Bool :=
  !required hs || (link hs ds).any fun env => env.all (verifies env ·.2)

end Production.Standard.General.Reference.Surface.Ownership

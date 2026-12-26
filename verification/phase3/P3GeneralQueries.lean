import P3GeneralDecisions
import P3GeneralEnclosure

/- The query consumes the same statically selected invocation as an
   ordinary expression. Keep its type dependencies. Neither the call nor
   its arguments become part of the caller's executable tree. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

def globalValue (row : String × Choice.Scalar) : Option (String × Operand) := do
  let x ← match row.2 with
    | .integer n => some (Operand.exact (.whole n))
    | .flag b => some (.exact (.flag b))
    | .text t => some (.text t)
    | .sequence _ => none
  return (row.1,x)

namespace Query

structure Checked where
  results : List (Result Abi)
  required : List Callee

def Checked.facts (q : Checked) :=
  (q.results.map (fun r => (r.type,r.binder)),q.required)

-- callAt can insert a temporary for argument routing and cleanup.
-- Never select a procedure by looking at the first nested call.
def headKey : Expr → Option Callee
  | .direct _ key _ => some key
  | .local _ _ body | .ensure body _ => headKey body
  | _ => none

def resultPorts (s : Scope) (call : Expr) : Option (List (Result Abi)) :=
  match call with
    | .callback _ _ target _ => do
      let sig ← indirectSignature (← s.typeOf target)
      guard (sig.results.length == 1)
      pure (sig.results.map fun t => Result.mk t none)
    | _ => do
      let key ← headKey call
      let (_,h) ← s.headers.find? (fun r => r.2.matchesContext key)
      let picked ← resolveInstance h key
      pure picked.head.outputs

def outputs (s : Scope) (call : Expr) : Option (List (Result Abi)) := do
  let actual ← s.pack call
  let results ← resultPorts s call
  guard (!results.isEmpty && actual == Resolved.Formation.valueTypes (results.map Result.type))
  return results

def callTree (s : Scope) (ts : Terms) : Option Expr := do
  let args ← ts.getLast?
  guard (args.text == "(" && ts.length ≥ 2)
  let target := ts.dropLast
  if let [name] := target then
    if name.id then return ← (← invoke s (expression s s.here.weight) name args).tree
  -- A computed procedure value is itself checked, even though no
  -- instance of the selecting expression is executed.
  let proc ← read s target
  let .base (.callback a) ← s.typeOf proc | none
  let groups := Choice.elements args.body
  guard (groups.length == a.inputs.length)
  let inputs ← (groups.zip a.inputs).mapM fun (terms,x) =>
    expect (expression s s.here.weight) (.base x.type) terms
  return .callback (← Calls.region ts) a.pureFn proc inputs

-- Resolve names in the original scope first. A :: binding may use
-- formals, but it must not capture runtime locals or accidentally
-- choose an outer name when an inner declaration shadows it. Validate
-- the already resolved tree in the declaration's narrower environment.
def declarationScope (s : Scope) : Scope :=
  {s with names := s.names.filter fun (_,d) =>
    s.here.head.inputs.any fun f => d.key == (f.binder,s.here.head.key.2)}

def inspect (s : Scope) (ts : Terms) : Option Checked := do
  let (_,key,args) ← imported s ts
  guard (key == "thor:intrinsics/result_type_of")
  let [actual] := Choice.elements args.body | none
  -- There are no runtime effects to import into an enclosing fn.
  -- In particular, do not run a host request to fabricate an operand.
  let here := {s.here with head := {s.here.head with pureFn := false}}
  let scope := {s with here,stagedValue := fun _ => none}
  let call ← callTree scope (grouped s.here.weight actual)
  if s.staticBinding then
    -- Computed target selection in a declaration requires a separate
    -- calling-context judgment. A callback formal needs no selector.
    if let .callback _ _ proc _ := call then
      let .name _ := proc | none
    return ⟨← outputs (declarationScope scope) call,refs call⟩
  return ⟨← outputs scope call,refs call⟩

-- Type identity and access are separate. A type declaration cannot
-- transfer the storage or the permissions of a returned view.
def plain : Abi → Abi
  | .protectedSlice => .base .slice
  | t => t

def member (c : SourceTypes) (value : Abi) : Option (SourceTypes × Calls.Ty) := do
  let t := plain value
  if let .base field := t then
    guard (Records.supported field)
    return (c,field)
  if let .big k := t then return (c,.record (Records.numericShape k))
  let carrier ← InlineScalar.layout t
  let key := carrier.layout.identity
  if let some prev := c.slots.lookup key then
    guard (prev == t)
    return (c,.record carrier)
  return ({c with records := carrier::c.records,slots := (key,t)::c.slots},.record carrier)

def describe (c : SourceTypes) (key : String) (rs : List (Result Abi)) :
    Option (SourceTypes × Abi) := do
  guard (!rs.isEmpty)
  if let [r] := rs then return (c,plain r.type)
  let mut acc := c
  let mut fields := []
  for (name,t) in Application.fields rs do
    guard (name != "_")
    let (next,field) ← member acc t
    acc := next
    fields := (name,field)::fields
  let shape ← Records.recordLayout key fields.reverse
  return ({acc with records := shape::acc.records},.base (.record shape))

def add (c : SourceTypes) (name key : String) (q : Checked) : Option SourceTypes := do
  guard (!c.occupied name && name != "_")
  let (updated,t) ← describe c key q.results
  if let .base v := t then return {updated with names := (name,v)::updated.names}
  return {updated with scalars := (name,t)::updated.scalars}

-- Local queries can use an existing instance without creating a new
-- unchecked dependency. Top-level queries close additional instances
-- through the package graph below.
def localQuery (s : Scope) (rhs : Terms) : Option Checked := do
  let q ← inspect s rhs
  guard (q.required.all fun k => k == s.here.head.key ||
    s.headers.any fun (_,h) => Lexical.concrete h && h.head.key == k)
  return q

def inFile (hs : Table) (row : Row) (rhs : Terms) : Option Checked := do
  let base ← hs.lookup "main"
  let scopeHead := {base with
    opened := row.opened
    weight := row.weight
    catalogue := {base.catalogue with source := row.raw,imports := row.opened,odinBounds := row.nativeBounds}}
  let globals ← base.globals.mapM globalValue
  inspect ⟨hs,scopeHead,[],globals,none,none,none,[],fun _ => none,true,[]⟩ rhs

structure Selection where
  row : Row
  rhs : Terms
  checked : Checked

def attempt (hs : Table) (g : Globals) (r : Row) : Option (Globals × Selection) := do
  let name::a::b::rhs := r.terms | none
  guard (binder name && a.text == ":" && b.text == ":" && (g.values.lookup name.text).isNone)
  let checked ← inFile hs r rhs
  let types ← add g.types name.text name.text checked
  return ({g with types},⟨r,rhs,checked⟩)

-- A header may depend on an alias declared later, possibly in another
-- file. Every provisional selection is checked again in the final table.
def provisional (host : Platform) (procs : List Row) (g : Globals) : Table :=
  procs.filterMap fun r => do
    let h ← sourceHeader g.types r
    let h ← h.transported host.host
    return (h.symbol,{h with globals := g.values})

def solve (host : Platform) (procs : List Row) :
    Nat → Globals → List Row → Option (Globals × List Demand × List Selection)
  | 0,_,_ => none
  | n+1,g,rows => do
    let (now,left) ← resolveTypes (pendingCost rows) g rows
    if left.isEmpty then return (now,[],[])
    -- Imports do not rename individual members. No procedure headers
    -- are needed for the ordinary constant/host-initializer path.
    if !left.any (fun r => r.terms.any (·.text == "result_type_of")) then
      return (now,← left.mapM demand,[])
    let hs := provisional host procs now
    let (next,missing,done) := left.foldl (fun (acc,todo,ok) r =>
      match attempt hs acc r with
      | some (updated,q) => (updated,todo,q::ok)
      | none => (acc,r::todo,ok)) (now,([] : List Row),([] : List Selection))
    if done.isEmpty then return (now,← left.mapM demand,[])
    guard (pendingCost missing < pendingCost rows)
    let (result,waiting,more) ← solve host procs n next missing.reverse
    return (result,waiting,done.reverse ++ more)

def gather (host : Platform) (procs rows : List Row) :=
  solve host procs (pendingCost rows + 1) {} rows

def recheck (hs : Table) (q : Selection) : Option (List Callee) := do
  let actual ← inFile hs q.row q.rhs
  guard (actual.facts == q.checked.facts)
  return actual.required

end Query

def declarations (host : Platform) (input : Origins.Prepared) :
    Option (Table × List Demand) := do
  let families := (← checkedPages host input).map Page.rows
  let (procs,other) := families.flatten.partition callable
  let (g,pending,used) ← Query.gather host procs other
  let hs ← assembleHeaders host families g pending
  if used.isEmpty then return (hs,pending)
  let final ← callingConvention host.host hs
  let refs ← used.mapM (Query.recheck final)
  let checked := hs.map fun (name,h) =>
    (name,if name == "main" then {h with queryRoots := refs.flatten.eraseDups} else h)
  return (checked,pending)

end Production.Standard.General.Reference.Surface

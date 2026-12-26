import P3RowGate

/- Bind a closed caller before running it. Both arms are parsed even when
   the actual Boolean arguments make one outcome unreachable. Sites are
   binding identities, not strings in the execution environment. -/
namespace Production.Standard.Contracts.Rows.Caller
open PartC Calls
set_option autoImplicit false

inductive TypeOf where
  | slice | table | list | flag
  deriving DecidableEq

def TypeOf.supports (k : TypeOf) : Contracts.Shape → Bool
  | .flat | .emptySlot => k == .slice
  | .rows => k == .table
  | .list => k == .list

structure Name where
  key : Site
  kind : TypeOf
  deriving DecidableEq

abbrev Helpers := List (String × Procedure)
structure Scope where
  helpers : Helpers
  locals : List (String × Name) := []
  fmt : Bool := false

def Scope.fresh (s : Scope) (x : Node) :=
  x.id && x.text != "_" && !(["append","in","return","if","for","defer","else"].contains x.text) &&
  (s.locals.lookup x.text).isNone && (s.helpers.lookup x.text).isNone

def Scope.declare (s : Scope) (x : Node) (k : TypeOf) : Option Scope := do
  guard (s.fresh x)
  return {s with locals := (x.text,⟨x.site,k⟩)::s.locals}

def Scope.find (s : Scope) (x : Node) (k : TypeOf) : Option Site := do
  let y ← s.locals.lookup x.text
  guard (y.kind == k)
  return y.key

inductive Flag where
  | const (b : Bool)
  | value (key : Site)

def flag (s : Scope) (x : Node) : Option Flag := do
  if ["true","false"].contains x.text then return .const (x.text == "true")
  return .value (← s.find x .flag)

structure Use where
  key : Site
  site : Site
  deriving DecidableEq

structure Call where
  atCall : Site
  inputs : List (Site × Use)
  flags : List (Site × Flag)
  formals : List Component
  paths : List Path

def application (s : Scope) (terms : List Node) (returns : Bool) : Option Call := do
  let [fn,args] := terms | none
  guard (args.text == "(")
  let p ← s.helpers.lookup fn.text
  let actual := arguments args.body
  guard (p.env.returning.isSome == returns && actual.length == p.parameters.length)
  let mut inputs : List (Site × Use) := []
  let mut flags := []
  for (name,nodes) in p.parameters.zip actual do
    if let some binder := p.env.flags.lookup name then
      let [x] := nodes | none
      flags := (binder,← flag s x)::flags
    else
      let v ← Contracts.lookup p.env.storage name
      let ref := v.shape == .emptySlot || v.shape == .list
      let x ← match nodes with
        | [x] => do guard (!ref); pure x
        | [op,x] => do guard (ref && op.text == "&"); pure x
        | _ => none
      let localName ← s.locals.lookup x.text
      guard (localName.kind.supports v.shape)
      inputs := (v.binder,⟨localName.key,x.site⟩)::inputs
  -- These formals are all exclusive at a transfer or traversal.
  guard (inputs.map (·.2.key)).Nodup
  return ⟨span fn.site args.site,inputs,flags,p.env.storage,← exits p⟩

inductive Condition where
  | flag (x : Flag)
  | call (a : Call)

def condition (s : Scope) (ts : List Node) : Option (Bool × Condition) := do
  let neg := ts.head?.any (·.text == "!")
  let rest := if neg then ts.drop 1 else ts
  if let [x] := rest then return (neg,.flag (← flag s x))
  return (neg,.call (← application s rest true))

inductive Stmt where
  | new (p key : Site) (k : TypeOf) (count : Nat)
  | fill (p table : Site) (count : Nat)
  | index (p key table : Site) (i : Nat)
  | store (p key : Site) (i : Nat) (v : BitVec 64)
  | print (p key : Site) (i : Nat)
  | free (p : Site) (u : Use) (later : Bool)
  | each (p : Site) (u : Use)
  | releaseItem (table : Use) (i : Nat)
  | call (a : Call)
  | save (key : Site) (neg : Bool) (test : Condition)
  | branch (neg : Bool) (test : Condition) (yes no : List Stmt)

def word (n : Node) := Blocks.number (ThorFrontResolve.spelling n.text)

def indexOf (n : Node) : Option Nat := do
  guard (n.text == "[")
  let [v] := n.body | none
  return (← word v).toNat

def make (args : Node) : Option (TypeOf × Nat) := do
  guard (args.text == "(")
  let [ty,[lit]] := arguments args.body | none
  let n := (← word lit).toNat
  guard (0 < n && n * 16 < 2^63)
  let dims := ty.filter (·.text == "[")
  guard (dims.all (·.body.isEmpty))
  match ty.map Node.text with
  | ["[","int"] => return (.slice,n)
  | ["[","[","int"] => return (.table,n)
  | _ => none

def loop (s : Scope) (ts : List Node) : Option Stmt := do
  let kw::name::op::rest := ts | none
  guard (kw.text == "for" && s.fresh name && op.text == "in")
  if let [xs,b] := rest then
    let container ← s.locals.lookup xs.text
    guard (b.text == "{" && [.table,.list].contains container.kind)
    let [one] := lines b.body | none
    let (p,row,_) ← deletion one
    guard (row.text == name.text)
    return .each p ⟨container.key,xs.site⟩
  let [z,dots,len,args,b] := rest | none
  guard (z.text == "0" && dots.text == "..<" && len.text == "len" && args.text == "(" && b.text == "{")
  let [xs] := args.body | none
  let [[dst,idx,eq,fn,alloc]] := lines b.body | none
  guard (dst.text == xs.text && idx.text == "[" && idx.body.map Node.text == [name.text] &&
    eq.text == "=" && fn.text == "make")
  let (.slice,n) ← make alloc | none
  return .fill (span fn.site alloc.site) (← s.find xs .table) n

def statement (s : Scope) (row : List Node) : Option (Stmt × Scope) := do
  let x::rest := row | none
  let site ← region row
  if x.text == "for" then return (← loop s row,s)
  if let some (p,y,deferred) := deletion row then
    let found ← s.locals.lookup y.text
    guard (found.kind != .flag)
    return (.free p ⟨found.key,y.site⟩ deferred,s)
  if x.text == "delete" then
    let [group] := rest | none
    let [table,idx] := group.body | none
    guard (group.text == "(")
    return (.releaseItem ⟨← s.find table .table,table.site⟩ (← indexOf idx),s)
  if let [point,fn,group] := rest then
    if x.text == "fmt" then
      guard (s.fmt && point.text == "." && fn.text == "println" && group.text == "(")
      let [source,idx] := group.body | none
      return (.print (span source.site idx.site) (← s.find source .slice) (← indexOf idx),s)
    if point.text == "[" && fn.text == "=" then
      return (.store (span x.site point.site) (← s.find x .slice) (← indexOf point) (← word group),s)
  if rest.head?.any (·.text == ":") then
    let _::op::tail := rest | none
    if op.text == "[" then
      let k ← match op.body.map Node.text,tail with
        | [],[ty] => do guard (ty.text == "int"); pure TypeOf.slice
        | ["dynamic"],[dim,ty] => do
          guard (dim.text == "[" && dim.body.isEmpty && ty.text == "int")
          pure TypeOf.list
        | _,_ => none
      return (.new site x.site k 0,← s.declare x k)
    guard (op.text == "=")
    if let [y,idx] := tail then
      let p := span y.site idx.site
      if y.text == "make" then
        let (k,n) ← make idx
        return (.new p x.site k n,← s.declare x k)
      if idx.text == "[" then
        return (.index p x.site (← s.find y .table) (← indexOf idx),← s.declare x .slice)
    let (neg,t) ← condition s tail
    return (.save x.site neg t,← s.declare x .flag)
  return (.call (← application s row false),s)

def parse : Nat → Scope → List (List Node) → Option (List Stmt)
  | _,_,[] => some []
  | 0,_,_::_ => none
  | fuel+1,s,row::rest => do
    let x::tail := row | none
    if x.text == "if" then
      let cond := tail.takeWhile (·.text != "{")
      let b::after := tail.drop cond.length | none
      let no ← match after with
        | [] => some []
        | [kw,blk] => do
          guard (kw.text == "else" && blk.text == "{")
          parse fuel s (lines blk.body)
        | _ => none
      let (neg,t) ← condition s cond
      let yes ← parse fuel s (lines b.body)
      return .branch neg t yes no :: (← parse fuel s rest)
    let (stmt,later) ← statement s row
    return stmt :: (← parse fuel later rest)

end Production.Standard.Contracts.Rows.Caller

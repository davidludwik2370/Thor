import P3GeneralOperands

/- A local procedure closes over declarations, never caller storage.
   A table contains every name visible at a particular definition. The
   graph indexes these snapshots by source site and enclosing instance.
   A simple name lookup cannot substitute an unrelated caller scope. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

namespace Lexical

abbrev Static := List (String × Operand)

structure Entry where
  template : Header
  visible : Table
  captured : Static

abbrev Network := List Entry
abbrev Stage := Network → Expr → Option Item

def roots (hs : Table) : Network := hs.map fun (_,h) => ⟨h,hs,[]⟩

def lookup (net : Network) (key : Callee) : Option Entry :=
  net.find? fun e => e.template.matchesContext key

def catalogue (net : Network) : Table :=
  net.map fun e => (e.template.symbol,e.template)

def concrete (h : Header) : Bool :=
  h.staged.isEmpty && h.variables.isEmpty

def initial (net : Network) : List Callee :=
  net.filterMap fun e => if concrete e.template then some e.template.head.key else none

-- A syntactic declaration is not an expression statement. Splitting
-- out just the signatures here permits forward and mutual references.
def procedure : Terms → Bool
  | _::a::b::kind::args::_ =>
    a.text == ":" && b.text == ":" && (kind.text == "fn" || kind.text == "proc") &&
      args.text == "("
  | _ => false

def fixed (ts : Terms) : Bool :=
  match ts with
  | _::a::b::_ => (a.text == ":" && b.text == ":") || (StaticGroup.parse ts).isSome
  | _ => false

def declaredNames (row : Terms) : Option (List String) := do
  let names := match StaticGroup.parse row with
    | some g => g.names
    | none => row.take 1
  guard (!names.isEmpty)
  return (names.map Calls.Node.text).filter (· != "_")

def forbidden (s : Scope) (name : String) : Bool :=
  (s.names.lookup name).isSome || s.here.catalogue.occupied name ||
  (s.here.opened.lookup name).isSome || (boundType s.here.head.key name).isSome

-- The catalogue's base types cover records and slices. Other typed
-- witnesses get a temporary formal at the header boundary only. Use
-- the parent's decoded type for that slot before entering the table.
def extraTypes (h : Header) : Substitution :=
  h.head.key.2.filterMap fun (k,v) => do
    let _::chars := k.toList.dropWhile (· != '$') | none
    let name := String.ofList chars
    let ty ← typeWitness h.catalogue v.ty
    if let .base _ := ty then none else return (name,ty)

def substitute (env : Substitution) : Abi → Abi
  | .base (.formal name) => (env.lookup name).getD (.base (.formal name))
  | .fixed n elem => .fixed n (substitute env elem)
  | t => t

def signatureOf (s : Scope) (row : Terms) : Option Header := do
  let outer := s.here
  let env := extraTypes outer
  let slots := env.map fun (x,_) => (x,Calls.Ty.formal x)
  let c := {outer.catalogue with names := slots ++ outer.catalogue.names}
  let h ← header c outer.opened outer.weight row
  if env.isEmpty then return h
  guard (h.variables.all fun x => (env.lookup x).isNone)
  let inputs := h.head.inputs.map fun f =>
    {f with param := {f.param with type := substitute env f.param.type}}
  let outputs := h.head.outputs.map fun r => {r with type := substitute env r.type}
  return {h with catalogue := outer.catalogue,head := {h.head with inputs,outputs}}

def child (s : Scope) (row : Terms) : Option Header := do
  let h ← signatureOf s row
  guard (h.symbol != "main" && !forbidden s h.symbol)
  let h ← h.transported s.here.platform
  return {h with head := {h.head with key := (h.head.key.1,enclosing s.here.head.key)}}

-- Declaration constants must resolve before the body can start. Each
-- pass removes at least one dependency. A cycle is left unresolved.
abbrev Define := Scope → Calls.Node → Terms → Option Scope

def pendingCost := StaticGroup.budget (id : Terms → Terms)

def pass (add : Define) (s : Scope) (rows : List Terms) :=
  rows.foldl (fun (scope,left) row =>
    match StaticGroup.parse row with
    | some g =>
      let n := scope.here.weight
      match StaticGroup.expand (staticCases scope) (selection scope n) n g with
      | some parts => (scope,parts.reverse ++ left)
      | none => (scope,row::left)
    | none => match row with
      | name::_::_::rhs => match add scope name rhs with
        | some next => (if name.text == "_" then scope else next,left)
        | none => (scope,row::left)
      | _ => (scope,row::left)) (s,([] : List Terms))

def constants (add : Define) : Nat → Scope → List Terms → Option Scope
  | _,s,[] => some s
  | 0,_,_ => none
  | n+1,s,rows => do
    let (next,left) := pass add s rows
    guard (pendingCost left.reverse < pendingCost rows)
    constants add n next left.reverse

structure Group where
  scope : Scope
  statements : List Terms
  children : Network

-- Check the captured operands even if the procedure never reads
-- them. Literal-derived trees have no runtime local or caller effect.
def staticOperand : Operand → Bool
  | .term e => constant e
  | .exact _ | .text _ => true

def finish (s : Scope) (actions : List Terms) (children : List Header) : Option Group := do
  guard (s.consts.all fun row => staticOperand row.2)
  return ⟨s,actions,children.map fun h => ⟨h,s.headers,s.consts⟩⟩

def openGroup (add : Define) (s : Scope) (rows : List Terms) : Option Group := do
  -- Ordinary local constants have the same lexical visibility when
  -- there is no sibling procedure or destructuring declaration.
  if !rows.any fixed then return ⟨s,rows,[]⟩
  let (functions,rest) := rows.partition procedure
  let (decls,actions) := rest.partition fixed
  let (shapes,values) := decls.partition fun r => r[3]?.any (·.text == "struct")
  let names := (← (functions ++ decls).mapM declaredNames).flatten
  guard (names.Nodup && !names.any (forbidden s))
  -- A nearer declaration shadows a same-named package declaration.
  let s := {s with consts := s.consts.filter (fun row => !names.contains row.1),
                   headers := s.headers.filter (fun row => !names.contains row.1)}
  let s ← constants add (pendingCost shapes) s shapes
  let children ← functions.mapM (child s)
  let entries := children.map fun h => (h.symbol,h)
  let visible := entries ++ s.headers
  let here ← constants add (pendingCost values) {s with headers := visible} values
  finish here actions children

-- A child receives only these static operands. Constants and callback
-- values can survive the parent. No stack keys from s.names are copied.
def inherited (h : Header) (xs : Static) : Static :=
  let bound := h.head.inputs.map Linking.Formal.name ++
    h.head.outputs.filterMap (fun r => r.binder.map Prod.fst) ++
    (h.head.key.2.filterMap fun (k,_) =>
      if k.startsWith "$" then some (k.drop 1).toString else none)
  xs.filter fun row => !bound.contains row.1

end Lexical
end Production.Standard.General.Reference.Surface

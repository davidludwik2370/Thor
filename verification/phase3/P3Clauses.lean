import P3CallSyntax

/- Source-side ownership clauses. Paths are parsed before type resolution
   and bound only after selecting the declaration and its specialization.
   The spelling of a guard is insufficient without its result identity. -/
namespace Production.Standard.Contracts
open PartC Calls
set_option autoImplicit false

inductive Kind where
  | read | write | exclusive | consume | take | owns | drain | returnView | returnOwned
  deriving DecidableEq

structure Condition where
  name : String
  positive : Bool
  deriving DecidableEq

structure Clause where
  kind : Kind
  names : List String
  test : Option Condition
  atClause : Site
  deriving DecidableEq

abbrev Annotation := List Clause

def tag : String → Option Kind
  | "read" => some .read
  | "write" => some .write
  | "exclusive" => some .exclusive
  | "consume" => some .consume
  | "take" => some .take
  | "owns" => some .owns
  | "drain" => some .drain
  | "return_view" => some .returnView
  | "return_owned" => some .returnOwned
  | _ => none

def path (ns : List Node) : Option String := do
  let parts ← (split "." ns).mapM fun item => do
    let [x] := item | none
    guard x.id
    pure x.text
  guard (!parts.isEmpty)
  return String.intercalate "." parts

def condition : List Node → Option (Option Condition)
  | [] => some none
  | [kw,x] => do
    guard (kw.text == "if" && x.id)
    return some ⟨x.text,true⟩
  | [kw,op,x] => do
    guard (kw.text == "if" && op.text == "!" && x.id)
    return some ⟨x.text,false⟩
  | _ => none

def clause (xs : List Node) : Option Clause := do
  let dot::kind::rest := xs | none
  guard (dot.text == ".")
  let k ← tag kind.text
  let p ← region xs
  if k == .returnOwned && rest.isEmpty then return ⟨k,[],none,p⟩
  let args::tail := rest | none
  guard (args.text == "(")
  let names ← (arguments args.body).mapM path
  guard (names.Nodup && (match k with
    | .owns => names.length == 2
    | .returnView => !names.isEmpty
    | _ => names.length == 1))
  let test ← condition tail
  guard (test.isNone || [Kind.take,.consume,.owns].contains k)
  return ⟨k,names,test,p⟩

structure Form where
  terms : Annotation
  site : Site

def annotation (n : Node) : Option Form := do
  let [key,eq,body] := n.body | none
  guard (n.text == "(" && key.text == "contract" && eq.text == "=" && body.text == "{")
  let parts := split "," body.body
  let items := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  guard (!items.isEmpty)
  return ⟨← items.mapM clause,span key.site body.site⟩

-- A semicolon inserted after the attribute ends the row but does
-- not move the attribute past an import or another declaration.
def attach : List (List Node) → Option (List (List Node))
  | [] => some []
  | [atSign,form]::tail => do
    if atSign.text == "@" then
      let next::rest := tail | none
      guard (!next.isEmpty)
      return (atSign::form::next)::(← attach rest)
    return [atSign,form]::(← attach tail)
  | row::tail => do return row::(← attach tail)

def leading : List Node → Option (Option Form × List Node)
  | x::attr::rest => do
    if x.text == "@" then return (some (← annotation attr),rest)
    return (none,x::attr::rest)
  | row => some (none,row)

-- Normalize the sole named boolean result used for conditional ownership.
-- The name remains bound in the interface. An explicit return expression
-- must be supplied. Implicit reads of a named slot need the full reader.
def normalized (row : List Node) : Option (List Node × Option String) := do
  if let [x,a,b,proc,args,arrow,out,body] := row then
    if out.text == "(" then
      let [name,colon,ty] := out.body | none
      guard (arrow.text == "->" && name.id && colon.text == ":" && ty.text == "bool")
      return ([x,a,b,proc,args,arrow,ty,body],some name.text)
  return (row,none)

-- One component per resolved formal or result path. These identities
-- belong to one specialization. Neither field nor argument order can
-- silently select a different clause.
inductive Shape where
  | flat | rows | emptySlot | list
  deriving DecidableEq

structure Component where
  name : String
  binder : Site
  shape : Shape
  deriving DecidableEq

structure Interface where
  inputs : List Component
  outputs : List Component
  flag : Option String

structure Demand where
  input : Component
  clause : Clause
  destination : Option Component
  deriving DecidableEq

inductive Origin where
  | owned
  | view (choices : List Component)
  deriving DecidableEq

structure Promise where
  result : Component
  clause : Clause
  origin : Origin
  deriving DecidableEq

structure Summary where
  demands : List Demand
  returns : List Promise
  deriving DecidableEq

def Kind.borrow : Kind → Bool
  | .read | .write | .exclusive => true
  | _ => false

def Kind.input : Kind → Bool
  | .owns | .returnView | .returnOwned => false
  | _ => true

def Kind.linear : Kind → Bool
  | .consume | .take | .exclusive | .drain => true
  | _ => false

def Kind.fits (k : Kind) (s : Shape) : Bool :=
  match k with
  | .read | .write | .consume => s == .flat || s == .rows
  | .take | .exclusive => s == .flat
  | .drain => s == .rows
  | _ => false

def lookup (fields : List Component) (name : String) :=
  fields.find? (·.name == name)

def demand (i : Interface) (cs : Annotation) (c : Clause) : Option Demand := do
  let [key] := c.names | none
  let v ← lookup i.inputs key
  guard (c.kind.fits v.shape)
  let moves := cs.filter fun d => d.kind == .owns && d.names.drop 1 == [key]
  if moves.isEmpty then return ⟨v,c,none⟩
  let [move] := moves | none
  guard (c.kind == .take && c.test == move.test)
  let dst ← lookup i.inputs (← move.names.head?)
  guard (dst.shape == .emptySlot || dst.shape == .list)
  return ⟨v,c,some dst⟩

def promise (i : Interface) (ds : List Demand) (c : Clause) : Option Promise := do
  let (result,sources) ←
    if let [r] := i.outputs then
      if r.name.isEmpty then some (r,c.names)
      else do
        let name::tail := c.names | none
        guard (name == r.name)
        some (r,tail)
    else do
      let name::tail := c.names | none
      pure (← lookup i.outputs name,tail)
  if c.kind == .returnOwned then
    guard sources.isEmpty
    return ⟨result,c,.owned⟩
  guard (c.kind == .returnView && !sources.isEmpty)
  let orig ← sources.mapM fun name => do
    let d ← ds.find? (·.input.name == name)
    guard (d.clause.kind.borrow && d.input.shape == result.shape)
    pure d.input
  return ⟨result,c,.view orig⟩

def covers (components used : List Component) : Bool :=
  used.Nodup && components.all used.contains && used.all components.contains

-- .owns implies write access to the destination. An explicit .write
-- for that destination adds no second parameter and cannot substitute
-- for the matching .take. Validate its identity and uniqueness first.
def targetWrite (i : Interface) (c : Clause) : Bool :=
  match c.names with
  | [key] => c.kind == .write && (lookup i.inputs key).any fun v =>
      v.shape == .emptySlot || v.shape == .list
  | _ => false

def resolve (i : Interface) (cs : Annotation) : Option Summary := do
  guard (!cs.isEmpty && (i.inputs.map Component.name).Nodup && (i.outputs.map Component.name).Nodup)
  guard (cs.all fun c => c.test.all fun t =>
    [Kind.take,.consume,.owns].contains c.kind && i.flag == some t.name && i.outputs.isEmpty)
  let extra := (cs.filter (targetWrite i)).map Clause.names
  guard extra.Nodup
  let ds ← (cs.filter fun c => c.kind.input && !targetWrite i c).mapM (demand i cs)
  let destinations := ds.filterMap Demand.destination
  guard (destinations.length == (cs.filter (·.kind == .owns)).length)
  guard (covers i.inputs (ds.map Demand.input ++ destinations))
  let ps ← (cs.filter fun c => c.kind == .returnView || c.kind == .returnOwned).mapM (promise i ds)
  guard (covers i.outputs (ps.map Promise.result))
  return ⟨ds,ps⟩

def interface (h : Header) (flag : Option String) : Interface :=
  let inputs := h.params.filterMap fun (name,b) =>
    if b.ty == .slice then some (Component.mk name b.atName .flat) else none
  let outputs := if h.result == some .slice then [Component.mk "" h.resultAt .flat] else []
  ⟨inputs,outputs,flag⟩

end Production.Standard.Contracts

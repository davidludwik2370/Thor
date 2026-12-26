import P3GeneralDisplay

/- Derive a collection of integer values or pairs from a filtered sequence or integer interval.
   The loop variables are visible only to the filter and producer. The
   source sees the original scope, even if a loop variable shadows it. -/
namespace Production.Standard.General.Reference.Surface
open PartC Resolved.Core
set_option autoImplicit false

structure Visits where
  lo : Expr
  hi : Expr
  inclusive : Bool
  entries : Locals
  fetch : Expr
  wrap : Expr → Expr

def visits (s : Scope) (p : Site) (names input : Terms) (cursor : Expr) :
    Option Visits := do
  -- A loop binder may shadow a local, but not another binder of this
  -- loop. Keep global type and procedure collisions outside this reader.
  let fresh := {s with names := [],consts := []}
  for sep in ["..<","..="] do
    if let [lo,hi] := Calls.split sep input then
      let entries ← forNames fresh names (.base .int)
      guard (entries.length == 1)
      let left ← expect (expression s s.here.weight) (.base .int) lo
      let right ← expect (expression s s.here.weight) (.base .int) hi
      return ⟨left,right,sep == "..=",entries,cursor,id⟩
  let saved : Callee := ((p.1,p.2.1,p.2.1),[])
  let it ← sequence s p input (.name saved) cursor
  let entries ← forNames fresh names it.element
  let fetch : Expr := .list ([it.fetch,cursor].take entries.length)
  return ⟨integer 0,it.extent,false,entries,fetch,.local [saved] it.initial⟩

-- Represent a pair as one typed entry. The ordered constructor
-- evaluates the key first, even if it will replace an older entry.
def payloads (s : Scope) (p : Site) (dest : Calls.Gather.Shape) (out : Terms) :
    Option (Expr × Expr) := do
  if let dots::rest := out then
    if dots.text == ".." then
      let arg ← read s rest
      let _ ← Spread.result dest (← s.typeOf arg)
      let atUse ← Calls.region out
      return (.primitive atUse (.spread dest) [arg],.primitive atUse (.spread dest) [])
  let parse := expect (expression s s.here.weight) (.base .int)
  if dest == some .pairs then
    let [k,v] := Calls.split "=" out | none
    let pair := fun a b => Resolved.Tree.primitive p (Operation.construct 2 (.base .int)) [a,b]
    return (pair (← parse k) (← parse v),pair (integer 0) (integer 0))
  return (← parse out,integer 0)

def gather (s : Scope) (dest : Calls.Gather.Shape) (node : Calls.Node) : Option Expr := do
  let [out,loop] := Calls.split "for" node.body | none
  let (iteration,test) ← match Calls.split "if" loop with
    | [source] => some (source,none)
    | [source,test] => some (source,some test)
    | _ => none
  let [names,input] := Calls.split "in" iteration | none
  let cursor : Callee := (node.site,[])
  let v ← visits s node.site names input (.name cursor)
  let exposed := visibleIterations v.entries
  let inside := {s with names := exposed ++ s.names,
                        consts := s.consts.filter (fun x => (exposed.lookup x.1).isNone)}
  let (emit,ignored) ← payloads inside node.site dest out
  let tag := fun b => Resolved.Tree.literal (Item.data (.flag b))
  let accept : Expr := .list [tag true,emit]
  let step ← match test with
    | none => some accept
    | some ts => do
      let ok ← expect (expression inside inside.here.weight) (.base .bool) ts
      pure (Resolved.Tree.conditional ok accept (.list [tag false,ignored]))
  let row : Expr := .local (v.entries.map (·.2.key)) v.fetch step
  return v.wrap (.gather node.site dest cursor v.lo v.hi v.inclusive row)

-- The materialized owner is separate from the header seen by the
-- caller. Comprehensions, make and clone expose the same lifetime.
def allocation (s : Scope) (rhs : Terms) : Option (Calls.Gather.Shape × Expr) := do
  if let some (dest,token) := Calls.Gather.destination rhs then
    if dest == some .keys && !token.body.any (·.text == "for") then
      return (dest,← read s rhs)
    return (dest,← gather s dest token)
  return (none,← newSlice s (expression s s.here.weight) (grouped s.here.weight rhs))

-- Restrict acquisition to constructor and call results. Only the
-- executing callee can supply an actual cleanup ticket. Even an
-- unqualified mutable result can turn out to designate a borrow.
def produced : Expr → Bool
  | .primitive _ .makeView _ | .primitive _ .cloneView _ | .direct .. => true
  | .conditional _ yes no => produced yes && produced no
  | .local _ _ body | .ensure body _ => produced body
  | _ => false

def factory (s : Scope) (rhs : Terms) : Option (Calls.Gather.Shape × Expr) := do
  let value ← read s rhs
  guard (produced value && (← s.typeOf value) == .base .slice)
  return (none,value)

-- Keep the release ticket outside a protected view. Only a scoped
-- declaration registers implicit cleanup. A plain binding can use
-- delete or defer delete at its own source site.
def gatherBinding (s : Scope) (xs : Terms) : Option OwnedBinding := do
  let name::rest := xs | none
  guard (available s name)
  let automatic := rest.head?.any (·.text == "~")
  let colon::sep::rhs := (if automatic then rest.drop 1 else rest) | none
  guard (colon.text == ":" && (sep.text == ">" || sep.text == "="))
  guard (!s.here.head.pureFn || automatic)
  let (dest,init) ← allocation s rhs <|> (if automatic then factory s rhs else none)
  guard (!s.here.head.pureFn || dest.isNone)
  let nested := match init with
    | .primitive _ (.makeRows level) _ => some level
    | _ => none
  let init := if automatic && dest.isNone then
    Resolved.Tree.primitive name.site .scopedOwner [init] else init
  let k : Callee := (name.site,[])
  let own : Callee := ((name.site.1,name.site.2.2,name.site.2.2),[])
  let imm := sep.text == ">"
  let locked := imm && dest.isNone
  let exposed : Expr := if locked then .primitive name.site .protect [.name own] else .name own
  let ty := match nested with
    | some level => Abi.rows level locked
    | none => if locked then Abi.protectedSlice else Abi.base (Calls.Gather.result dest)
  let d : Local := ⟨k,.value ty,imm⟩
  let next := {s with names := (name.text,d)::s.names,
                      explicitOwners := if automatic && (dest.isSome || s.here.head.pureFn) then s.explicitOwners else (k,own)::s.explicitOwners}
  return ⟨next,fun body =>
    let use : Expr := .local [k] exposed body
    .local [own] init (if automatic then .ensure use (.primitive name.site .release [.name own])
      else use)⟩

end Production.Standard.General.Reference.Surface

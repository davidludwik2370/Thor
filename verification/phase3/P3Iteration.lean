import P3Places
import P3IterationParts

namespace Production.Standard.Calls.Iteration
open PartC
set_option autoImplicit false

def parse (c : Check) (head : Node) (terms : List Node) : Option Parts := do
  let lhs := terms.takeWhile (·.text != "in")
  let sep::rhs := terms.drop lhs.length | none
  let read := expr c c.here.weight
  -- The identifier in a range header introduces a binding, even
  -- without a written type. Resolve both ends before extending c.
  -- Both inferred and explicitly typed bounds must be machine ints.
  let name::_ := lhs | none
  if lhs.length == 1 || lhs[1]?.any (·.text == ":") then
    guard (lhs.length == 1 || lhs.tail.map Node.text == [":","int"])
    let low := rhs.takeWhile (fun x => x.text != "..<" && x.text != "..=")
    let op::high := rhs.drop low.length | none
    let a ← argumentIndex read low
    let b ← argumentIndex read high
    let child ← if name.text == "_" then some c else localInt c name
    return rangeSteps head.site op.site sep.site name.site (op.text == "..=") a b child
  else
    let [value,comma,pair] := lhs | none
    guard (comma.text == "," && pair.text == "(")
    let [idx,colon,ty] := pair.body | none
    guard (colon.text == ":" && idx.text != value.text && (c.catalogue.names.lookup ty.text).isNone)
    let bits ← width ty.text
    -- Read the header once. Each visit retrieves the current element,
    -- never a copy of the original sequence taken at entry.
    let input ← read rhs
    guard (input.ty == some .slice)
    let elem := if value.text == "_" then none else some value.site
    let child ← if elem.isSome then localInt c value else some c
    let child ← localInt child idx
    let child := if ty.text == "int" then child else
      {child with indexTypes := (idx.site,ty.text)::child.indexTypes}
    return byValue head.site sep.site idx.site ty.site elem bits input.code child

def compile (p : Site) (parts : Parts) (code : List Step) : List Step :=
  parts.entry ++ [.loop p parts.test (parts.visit ++ code)]

-- A range variable belongs to the native loop. Its assignment
-- diagnostic has no secondary Thor immutability declaration. The
-- by-value element has a different native diagnostic span that
-- requires the original statement, so leave it for the full reader.
def diagnostic (parts : Parts) (e : Cause) : Option Cause := do
  if e.rule == "binding-immutable" then
    if let [atName] := e.related then
      guard (parts.element != some atName)
      if parts.rangeName == some atName then return ⟨"check","loop-typed",e.location,[]⟩
  return e

-- A do statement owns the rest of its row. For an ordinary block the
-- final brace must be the only body at this syntactic level.
def rows (terms : List Node) : Option (List Node × List (List Node)) := do
  let before := terms.takeWhile (fun x => x.text != "{" && x.text != "do")
  let x::after := terms.drop before.length | none
  if x.text == "do" then
    guard (!after.isEmpty)
    return (before,[after])
  guard after.isEmpty
  return (before,Choice.statements x.body)

end Production.Standard.Calls.Iteration

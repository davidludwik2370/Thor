import P3Types

/- Compare declaration identities in the defining file's catalogue.
   Specialization adds its own type variables to this catalogue, never
   the caller's import aliases. Value lookup remains separate. -/
namespace Production.Standard.Calls.Predicate
open PartC Choice
set_option autoImplicit false

def isMember (key : String) := key == "in" || key == "not_in"

def includes (c : Catalogue) (ty : Ty) (rhs : Terms) : Option Bool := do
  let [box] := ungroup rhs | none
  guard (box.text == "[")
  let types ← (elements box.body).mapM c.resolve
  guard (ty.concrete && !ty.callable && types.all fun t => t.concrete && !t.callable)
  return types.contains ty

def comparison (c : Catalogue) (left : Terms) (op : String) (right : Terms) : Option Scalar := do
  let ty ← c.resolve left
  guard (ty.concrete && !ty.callable)
  if isMember op then return .flag ((← includes c ty right) != (op == "not_in"))
  guard (op == "==" || op == "!=")
  let other ← c.resolve right
  guard (other.concrete && !other.callable)
  return .flag ((ty == other) != (op == "!="))

def eval (c : Catalogue) : Nat → Evaluate
  | 0,_ => none
  | n+1,xs => do
    let f := eval c n
    if tagged xs then return ← f (← one c.constants f xs)
    if let some (_,i) := outer xs then
      let left := xs.take i
      if (c.resolve left).isSome then
        return ← comparison c left (← xs[i]?).text (xs.drop (i+1))
    scalarStep c.constants f xs

-- Keep the individual comma-separated predicates and their original
-- byte spans. A malformed/unknown operand cannot count as a false clause.
def detach (row : Terms) : Option (Terms × Rows) := do
  let before := row.takeWhile (·.text != "where")
  let _::rest := row.drop before.length | return (row,[])
  let body ← rest.getLast?
  guard (body.text == "{" && !rest.dropLast.isEmpty)
  let clauses := elements rest.dropLast
  guard (!clauses.isEmpty && clauses.all (!·.isEmpty))
  return (before ++ [body],clauses)

def violations (c : Catalogue) (weight : Nat) (clauses : Rows) : Option (List Cause) := do
  let checked ← clauses.mapM fun xs => do
    let .flag value ← eval c weight xs | none
    return (value,← region xs)
  let some (_,whereAt) := checked.find? (!·.1) | return []
  return [⟨"check","expr-constraint",whereAt,[]⟩]

end Production.Standard.Calls.Predicate

import P3Choice

/- A declaration group has two boundaries. Choose the active syntax in
   the incoming environment. Then resolve the individual definitions
   together with all other declarations in the same scope. Exposing a
   partial scope as the final answer is never permitted. -/
namespace Production.Standard.General.Reference.Surface.StaticGroup
open PartC Calls
set_option autoImplicit false

structure Group where
  names : List Node
  colon : Node
  sep : Node
  values : Choice.Terms

def parse (row : Choice.Terms) : Option Group := do
  let _::comma::_ := row | none
  guard (comma.text == ",")
  let lhs := row.takeWhile (·.text != ":")
  let a::b::xs := row.drop lhs.length | none
  guard (a.text == ":" && b.text == ":" && !xs.isEmpty)
  let names ← (arguments lhs).mapM fun ns => do
    let [n] := ns | none
    guard (n.id || n.text == "_")
    return n
  guard (names.length > 1)
  return ⟨names,a,b,xs⟩

def unwrap : Nat → Choice.Terms → Choice.Terms
  | n+1,[x] => if x.text == "(" then unwrap n x.body else [x]
  | _,ts => ts

-- Inactive arms must have value-arm syntax, but can use names and
-- even result arities which do not apply to this configuration.
def wellShaped (skip : Bool) (body : Choice.Terms) : Bool :=
  match Choice.statements body with
  | [one] =>
    if one.any (fun x => ["break","fallthrough"].contains x.text) then
      skip && one.map Node.text == ["break"]
    else !(arguments one).any List.isEmpty
  | _ => false

def pick (env : Choice.Constants) (eval : Choice.Evaluate) (ts : Choice.Terms) (skip := false) :
    Option Choice.Terms := do
  let _::_::rest := ts | none
  let body ← rest.getLast?
  let cases ← Choice.parseCases (!rest.dropLast.isEmpty) body.body
  guard (cases.ordered.all (fun arm => wellShaped skip arm.body) && cases.otherwise.any (wellShaped skip))
  Choice.one env eval ts

-- A switch that fills ONE of several written positions keeps its
-- position. Only a switch supplying the entire pack distributes it.
def select (env : Choice.Constants) (eval : Choice.Evaluate) (n : Nat)
    (ts : Choice.Terms) (skip := false) : Option Choice.Terms := do
  let xs := unwrap n ts
  if Choice.tagged xs && !(xs.any (·.text == ",")) then
    return ← pick env eval xs skip
  return ts

def discharge (g : Group) (values : Choice.Rows) : Option Choice.Rows := do
  guard (values.length == g.names.length && !values.any List.isEmpty)
  return (g.names.zip values).map fun (name,rhs) => name::g.colon::g.sep::rhs

def expand (env : Choice.Constants) (eval : Choice.Evaluate) (n : Nat) (g : Group) :
    Option Choice.Rows := do
  let chosen ← select env eval n g.values
  discharge g (arguments chosen)

-- Each declaration in a group has its own dependency. Unopened groups
-- have one additional unit for the choice itself. No extra search
-- allowance is required for a cycle or a missing reference.
def cost (row : Choice.Terms) : Nat :=
  match parse row with
  | none => 1
  | some g => g.names.length + 1

def budget {α : Type} (terms : α → Choice.Terms) (rows : List α) :=
  (rows.map fun r => cost (terms r)).sum

end Production.Standard.General.Reference.Surface.StaticGroup

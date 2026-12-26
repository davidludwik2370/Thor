import P3GeneralSourceArrayStorage
import P3GeneralChoice

/- Scalar labels. Keep a single selector and one list of converted
   operands per label. The same partition drives ordinary search and the
   guard of a compile-time demand. -/
namespace Production.Standard.General.Source.Raw.Body.Switch
open PartC (Site)
open ThorFrontParse (Tree)
open Production.Standard.General.Choice Resolved.Core Control
set_option autoImplicit false

def operation : Relation → Calls.Op
  | .eq => .eq | .ne => .ne | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge

def relation : String → Option Relation
  | "!=" => some .ne | "<" => some .lt | "<=" => some .le
  | ">" => some .gt | ">=" => some .ge | _ => none

-- The operands here have already passed the scalar conversion at
-- their individual positions. In particular comparisons on a Boolean
-- selector are limited to equality and inequality.
def domain (p : Site) : Domain Item where
  bit b := .data (.flag b)
  read := operations.truth
  boolean b := by cases b <;> rfl
  test r x y := match operations.prim p (.binary (operation r)) [x,y] with
    | .finish (.normal [.data (.flag true)]) => true
    | _ => false

theorem compare {p r x y b} (h : operations.prim p (.binary (operation r)) [x,y] =
    .finish (.normal [.data (.flag b)])) : (domain p).test r x y = b := by
  cases b <;> simp [domain,h]

inductive Kind where
  | condition
  | compare (op : Relation)
  | bounds (inclusive : Bool)

def pattern : Kind → List (Term Item) → Option (Pattern Item × List (Term Item))
  | .condition,x::rest => some (.condition x,rest)
  | .compare op,x::rest => some (.dynamic op x,rest)
  | .bounds b,x::y::rest => some (.bounds b x y,rest)
  | _,_ => none

def labels : List Kind → List (Term Item) → Option (List (Pattern Item) × List (Term Item))
  | [],args => some ([],args)
  | k::ks,args => do
    let (x,more) ← pattern k args
    let (xs,rest) ← labels ks more
    return (x::xs,rest)

theorem width {ks args ps rest} (ok : labels ks args = some (ps,rest)) :
    ps.length = ks.length := by
  induction ks generalizing args ps with
  | nil => simp [labels] at ok; simp [← ok.1]
  | cons k ks ih =>
    simp only [labels,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨⟨p,ys⟩,_,⟨qs,zs⟩,more,eq⟩ := ok
    cases eq
    simpa using ih more

-- Each application in a result row occupies one source position.
-- Its width can be greater than one. Only the assignment form permits
-- the empty payload represented by "keep".
inductive Payload where
  | yield (places : List (Site × Nat))
  | keep

structure Shape where
  atUse : Site
  selector : Option Site
  ty : Ground
  tests : List Site
  rows : List (List Kind × Payload)
  preferred : List Ground

def Payload.count : Payload → Nat
  | .yield ps => ps.length
  | .keep => 0

def Payload.ports (want : Wiring.Pack) (writing : Bool) :
    Payload → Option (List (Site × Wiring.Pack))
  | .keep => if writing then some [] else none
  | .yield ps => do
    let mut rest := want
    let mut result := []
    for (k,n) in ps do
      guard (0 < n && n ≤ rest.length)
      result := (k,rest.take n)::result
      rest := rest.drop n
    guard rest.isEmpty
    return result.reverse

def Shape.inputs (s : Shape) (want : Wiring.Pack) (writing : Bool) :
    Option (List (Site × Wiring.Pack)) := do
  guard (!want.isEmpty && want.all (·.2 == .value))
  let ports := (s.selector.toList ++ s.tests).map fun p => (p,[(s.ty,Wiring.Role.value)])
  let bodies ← s.rows.mapM fun (_,b) => b.ports want writing
  return ports ++ bodies.flatten

theorem keepOnly {want write xs} (h : Payload.ports want write .keep = some xs) :
    write = true ∧ xs = [] := by
  simp [Payload.ports] at h
  exact h

-- Source order among tests and within each result is preserved.
-- Separate the two streams to let a leading default depend on later
-- labels, without evaluating any unselected result or rereading a tag.
def alternatives : List (List Kind × Payload) → List (Term Item) → List (Term Item) →
    Option (List (Row Item (General.Choice.Result Item)))
  | [],[],[] => some []
  | [],_,_ => none
  | (ks,p)::rows,tests,values => do
    let (ps,ts) ← labels ks tests
    guard (p.count ≤ values.length)
    let out := match p with
      | .keep => Result.keep
      | .yield _ => Result.yield (values.take p.count)
    return (ps,out) :: (← alternatives rows ts (values.drop p.count))

theorem groups {spec tests results rows} (ok : alternatives spec tests results = some rows) :
    rows.map (·.1.length) = spec.map (·.1.length) := by
  induction spec generalizing tests results rows with
  | nil => cases tests <;> cases results <;> simp_all [alternatives]
  | cons head rest ih =>
    rcases head with ⟨ks,p⟩
    simp only [alternatives,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨⟨ps,ts⟩,found,_,_,tail,more,rfl⟩ := ok
    simp [width found,ih more]

def evaluate (s : Shape) (dst args : List (Term Item)) : Term Item :=
  let (x,terms) := if s.selector.isSome then (args.head?,args.drop 1) else (none,args)
  match alternatives s.rows (terms.take s.tests.length) (terms.drop s.tests.length) with
  | none => Resolved.malformed "switch result partition"
  | some rows =>
    if dst.isEmpty then choose (domain s.atUse) s.atUse x rows none
    else writeChoice (domain s.atUse) s.atUse x rows dst (Slot.write s.atUse)

end Production.Standard.General.Source.Raw.Body.Switch

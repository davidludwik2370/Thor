import ThorParsedOrder

/- Separate the operands of a simultaneous local declaration before any
   name is installed. Blank slots consume a value. The optional type and
   source attributes are not runtime arguments. -/
namespace ThorParsedLocal
open ThorParsedTree ThorParsedEval ThorOccurrenceProject
open ThorParsedBodies (span kind)
open ThorExpressions (Engine Signal next evaluate execute lower)
open ThorLocalTyping (Id Scope Slot install Installs)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

structure Parts where
  origin : Node
  attributes : List Tree
  names : List Tree
  annotation : List Tree
  values : List Tree

def elements (t : Tree) := !t.info.any Node.trivia

def pieces (n : Node) (children : List Tree) : Option Parts := do
  guard (n.row.kind == "Declaration")
  let xs := children.filter elements
  let attrs ← n.row.wire.groups.lookup "attributes"
  let ids ← n.row.wire.groups.lookup "names"
  let vals ← n.row.wire.groups.lookup "values"
  let ty := (n.row.wire.roles.lookup "type").toList
  let data := xs.drop attrs.length
  let rest := data.drop ids.length
  let a := xs.take attrs.length
  let names := data.take ids.length
  let ann := rest.take ty.length
  let rhs := rest.drop ty.length
  guard (!ids.isEmpty && (!vals.isEmpty || !ty.isEmpty))
  guard (a.map span == attrs.map some && names.map span == ids.map some &&
    ann.map span == ty.map some && rhs.map span == vals.map some)
  guard (names.all fun t => kind t == some "Ident")
  return ⟨n,a,names,ann,rhs⟩

theorem parts {n children d} (ok : pieces n children = some d) :
    n = d.origin ∧
    d.attributes ++ (d.names ++ (d.annotation ++ d.values)) = children.filter elements ∧
    d.names ≠ [] ∧ (∀ t ∈ d.names, kind t = some "Ident") ∧
    (∃ vs, n.row.wire.groups.lookup "values" = some vs ∧ d.values.map span = vs.map some) ∧
    d.annotation.map span = (n.row.wire.roles.lookup "type").toList.map some := by
  simp [pieces,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨_,attrs,_,ids,_,vs,values,⟨nonempty,_⟩,⟨_,names,ann,rhs⟩,idsOk,rfl⟩ := ok
  refine ⟨rfl,?_,?_,idsOk,⟨vs,values,by simpa using rhs⟩,by simpa using ann⟩
  · simp only [← List.drop_drop, List.take_append_drop]
  · intro h
    dsimp only at h
    rw [← List.map_drop,← List.map_take,h] at names
    simp [nonempty] at names

def nameOf (t : Tree) : Option Id := do
  let n ← t.info
  guard (n.row.kind == "Ident")
  return (n.row.name,n.row.span.1)

def accept (d : Parts) (slots : List Slot) :=
  d.names.map nameOf == slots.map (fun p => some p.1)

-- Scope here is the *old* scope. The continuation is not entered on
-- abnormal return. Type-directed slot construction is a B3 obligation.
variable {W : Type}

def before (a : Scope → Engine W Task) (s : Scope) (xs : List Tree) :=
  supply (fun vs w => .ok w vs) (xs.map (observe (a s))) []

-- The candidate scope is internal until the final value is available.
def commit (old fresh : Scope) : ThorExpressions.Out W → ThorExpressions.Out (Scope × W)
  | .ok w xs => .ok (fresh,w) xs
  | .leave reason w => .leave reason (old,w)
  | .diverge trace => .diverge (old,trace)

def start (a : Scope → Engine W Task) (s : Scope) (d : Parts) (slots : List Slot)
    (w : W) : Option (ThorExpressions.Out (Scope × W)) := do
  guard (accept d slots)
  let out ← install s slots
  return commit s out (before a s d.values w)

theorem scope {a : Scope → Engine W Task} {s d slots w r} (ok : start a s d slots w = some r) :
    d.names.map nameOf = slots.map (fun p => some p.1) ∧
    ∃ out, Installs s slots out ∧ commit s out (before a s d.values w) = r := by
  simp [start,guard,accept,Option.bind_eq_some_iff] at ok
  obtain ⟨same,o,k,rfl⟩ := ok
  exact ⟨same,o,ThorLocalTyping.installExact.mp k,rfl⟩

theorem abrupt {a : Scope → Engine W Task} {s d slots w r} (ok : start a s d slots w = some r) :
    (∀ k u, before a s d.values w = .leave k u → r = .leave k (s,u)) ∧
    (∀ u, before a s d.values w = .diverge u → r = .diverge (s,u)) := by
  obtain ⟨_,_,_,rfl⟩ := scope ok
  constructor
  · intro k u h; rw [h,commit]
  · intro u h; rw [h,commit]

theorem operands (a : Engine W Task) (sig : Signal W) (xs : List Tree) (w) :
    evaluate a sig (gather (xs.map compile)) w =
    supply (fun vs u => .ok u vs) (xs.map (observe a)) [] w := by
  have h := collect a sig (fun vs u => .ok u vs) (xs.map compile) [] w
  rw [List.map_map,show evaluate a sig ∘ compile = observe a from funext (result a sig)] at h
  cases k : evaluate a sig (gather (xs.map compile)) w <;> simpa [k,next] using h

theorem initializers {a : Scope → Engine W Task} {s d slots w r}
    (ok : start a s d slots w = some r)
    {J : Type} {b : Engine W J} {emit} (sig : Signal W)
    (l : ThorExpressions.Link (a s) b emit) :
    ∃ out, Installs s slots out ∧ commit s out (execute b sig (lower emit (gather (d.values.map compile))) w) = r := by
  obtain ⟨_,out,h,eq⟩ := scope ok
  exact ⟨out,h,by rw [ThorExpressions.preserved l sig,operands]; exact eq⟩

end ThorParsedLocal

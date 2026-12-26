import ThorIndexDelivery

/- Rust frontend after JSON decoding, before the role spans have been
   replaced by node indices. The grammar has no feature overrides.
   Candidate lists are in insertion order, including equal-span wrappers. -/
namespace ThorIndexFrontend
open ThorInput ThorIndexRoute ThorIndexSource
open ThorIndexBytes (Example raw)

structure Edges (α : Type) where
  roles : List (String × α)
  groups : List (String × List α)
  deriving DecidableEq, Repr

structure Row where
  kind : String
  span : Span
  parent : Option Nat
  name : String
  op : String
  mode : Int
  wire : Edges Span
  deriving DecidableEq, Repr

abbrev Wire := List Row
abbrev Links := List (Edges Nat)

def descends (w : Wire) (owner : Nat) : Nat → Nat → Bool
  | 0,_ => false
  | fuel+1,id => match w[id]?.bind Row.parent with
    | none => false
    | some p => p == owner || descends w owner fuel p

def prefer (descendant : Nat → Bool) (ids : List Nat) :=
  ids.find? descendant <|> ids.head?

theorem priority (f : Nat → Bool) (before after : List Nat) (id : Nat)
    (earlier : before.find? f = none) (child : f id = true) :
    prefer f (before ++ id :: after) = some id := by
  simp [prefer,List.find?_append,earlier,child]

def resolveSpan (w : Wire) (owner : Nat) (s : Span) : Option Nat :=
  let ids := w.zipIdx.filterMap fun (n,i) =>
    if n.span == s && i != owner then some i else none
  prefer (descends w owner w.length) ids

def resolveEdges (r : Span → Option Nat) (e : Edges Span) : Edges Nat :=
  ⟨e.roles.filterMap fun (k,s) => (r s).map (k,·),
   e.groups.map fun (k,g) => (k,g.filterMap r)⟩

def normalize (w : Wire) : Links :=
  w.zipIdx.map fun (row,i) => resolveEdges (resolveSpan w i) row.wire

def rowOK (src : Bytes) (n : Row) (i : Nat) : Bool :=
  n.span.1 ≤ n.span.2 && n.span.2 ≤ src.length &&
  (match n.parent with
   | none => i == 0 && n.kind == "File"
   | some p => p < i) &&
  (n.kind != "Ident" || field src n.span == word n.name)

def one : List α → Option α
  | [x] => some x
  | _ => none

def children (w : Wire) (i : Nat) :=
  w.zipIdx.filterMap fun (n,j) => if n.parent == some i then some j else none

def up (w : Wire) (id : Nat) (kind : String) : Option Nat := do
  let i ← (← w[id]?).parent
  guard ((← w[i]?).kind == kind)
  return i

-- An unrelated fallback candidate cannot become a proof of a direct
-- role, even when the resulting bytes would happen to spell the same name.
def role (w : Wire) (links : Links) (i : Nat) (name : String) : Option Nat := do
  let j ← (← links[i]?).roles.lookup name
  guard ((← w[j]?).parent == some i)
  return j

def group (w : Wire) (links : Links) (i : Nat) (name : String) : Option (List Nat) := do
  let js ← (← links[i]?).groups.lookup name
  guard (js.all fun j => (w[j]?.bind Row.parent) == some i)
  return js

def ident (w : Wire) (i : Nat) : Option Span := do
  let n ← w[i]?
  guard (n.kind == "Ident")
  return n.span

def param (w : Wire) (ls : Links) (i : Nat) : Option (List (Span × Ty)) := do
  guard ((← w[i]?).kind == "Field")
  let j ← role w ls i "type"
  let slice := (← w[j]?).kind == "ArrayType"
  let element ← if slice then do
      guard (((← ls[j]?).roles.lookup "len").isNone)
      role w ls j "elem"
    else some j
  guard ((← w[element]?).kind == "Ident" && (← w[element]?).name == "int")
  let names ← group w ls i "names"
  guard (!names.isEmpty)
  let spans ← names.mapM (ident w)
  return spans.map (·,if slice then Ty.slice else Ty.int)

def unpack (w : Wire) (ls : Links) : Option Packet := do
  let id ← one (w.zipIdx.filterMap fun (x,i) => if x.kind == "Index" then some i else none)
  let ret ← up w id "Return"
  let block ← up w ret "Block"
  let proc ← up w block "Procedure"
  let decl ← up w proc "Declaration"
  guard ((← up w decl "File") == 0 && (← role w ls proc "body") == block)
  guard ((← group w ls ret "values") == [id] && (← group w ls decl "values") == [proc])
  let name ← ident w (← one (← group w ls decl "names"))
  let sig ← role w ls proc "type"
  guard ((← w[sig]?).kind == "ProcedureType")
  let formals ← role w ls sig "params"
  let result ← role w ls sig "results"
  let out ← one (children w result)
  let ty ← role w ls out "type"
  guard ((← group w ls out "names").isEmpty && (← w[ty]?).kind == "Ident" &&
         (← w[ty]?).name == "int")
  let decls ← (children w formals).mapM (param w ls)
  let base ← ident w (← role w ls id "expr")
  let j ← role w ls id "index"
  let b ← w[j]?
  let neg := b.kind == "Unary" && b.op == "-"
  if neg then
    let x ← role w ls j "expr"
    guard ((← w[x]?).kind == "Literal" && (← w[x]?).op == "integer")
  else
    guard (b.kind == "Ident")
  let modes ← [id,ret,block,proc].mapM fun i => w[i]?.map Row.mode
  return ⟨name,(← w[block]?).span.1,decls.flatten,(← w[id]?).span,base,b.span,
    neg,modes,(← w[sig]?).mode⟩

def parse (src : Bytes) (w : Wire) : Option Packet := do
  guard (w.zipIdx.all fun (n,i) => rowOK src n i)
  unpack w (normalize w)

-- Require the same field decisions on a restored normalized arena.
def warm (src : Bytes) (w : Wire) (ls : Links) : Option Packet := do
  guard (ls == normalize w)
  guard (w.zipIdx.all fun (n,i) => rowOK src n i)
  unpack w ls

theorem restored (src w) : warm src w (normalize w) = parse src w := by
  simp [warm,parse,guard]

theorem differs {w ls} (src) (changed : ls ≠ normalize w) : warm src w ls = none := by
  simp [warm,guard,changed]

-- Production syntax
-- Keep the tie-breaking order tied to the two production routines.
def resolverText := r###"fn is_descendant(nodes: &[Node], id: NodeId, ancestor: NodeId) -> bool {
    let mut parent = nodes[id.0].parent;
    while let Some(id) = parent {
        if id == ancestor {
            return true;
        }
        parent = nodes[id.0].parent;
    }
    false
}
fn resolve_span(
    nodes: &[Node],
    spans: &SpanIndex,
    span: Span,
    relative: NodeId,
) -> Option<NodeId> {
    let candidates = spans.get(&span)?;
    candidates
        .iter()
        .find(|id| **id != relative && is_descendant(nodes, **id, relative))
        .or_else(|| candidates.iter().find(|id| **id != relative))
        .copied()
}
"###

def adapter := include_str "../rust/src/ast.rs"

set_option maxRecDepth 80000 in
set_option maxHeartbeats 6000000 in
theorem installed_roles :
    String.ofList ((adapter.toList.drop 35858).take 621) = resolverText := by
  decide +kernel

end ThorIndexFrontend

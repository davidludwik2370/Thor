import P3GeneralSourceViews
import P3GeneralZip

namespace Production.Standard.General.Source.Raw
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

-- Follow only bare, transparent constant aliases. Each initializer
-- uses its own file's scope and loses its own key on descent. A
-- variable, missing selection, alias cycle or stored callback cannot
-- acquire a predeclared identity by its final spelling.
def nativeAlias (s : Universe) (a : Catalog.Answers) : Site → Option String :=
  expand s a (fun earlier d => do
    guard ((header d.binder.declaration).wire.roles.lookup "type").isNone
    match ← binding s a d.unit d.value with
    | .inl n => some n
    | .inr e => earlier e.site) (declarations s)

def nativeAt (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Frames)
    (t : Tree) : Option String := do
  match ← binding s a u t bs with
  | .inl n => some n
  | .inr e => nativeAlias s a e.site

namespace Columns
abbrev Row := List (String × Ground)
def type (row : Row) := Ground.aggregate "soa[]" row

def element (row : Row) := Ground.aggregate "soa.row" row

-- The two structural values have no address of their own here.
-- A copied row contains inline elements, a view contains only loans.
def structural : Ground → Bool
  | .aggregate "soa[]" _ | .aggregate "soa.row" _ => true
  | _ => false

-- The column descriptors form a value, with one loan per field. Each
-- width comes from that field's slice representation. Capture all
-- operands in source order before computing one common extent.
def gather (row : Row) (xs : List Item) : Option (List (String × General.Sequence)) := do
  guard (row.length == xs.length)
  (row.zip xs).mapM fun ((n,elem),x) => do return (n,← Slot.region elem x)

-- Once captured, all columns have the same extent. Reading it never
-- touches an element or re-evaluates a column expression.
def count (row : Row) (base : Item) : Option Nat := do
  let (_,elem) ← row.head?
  let .array (first::_) := base | none
  return (← Slot.region elem first).count

def capture (row : Row) (xs : List Item) : Option Item := do
  let shortened ← Services.zip (← gather row xs)
  return .array (shortened.map fun c => .data (.view c.2.backing))

theorem cut {row xs y} (ok : capture row xs = some y) :
    ∃ src n out, gather row xs = some src ∧ Services.extent src = some n ∧
      src.mapM (Services.shorten n) = some out ∧
      y = .array (out.map fun c => .data (.view c.2.backing)) := by
  obtain ⟨src,inputs,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨ys,zipped,result⟩ := Option.bind_eq_some_iff.mp more
  unfold Services.zip at zipped
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp zipped
  obtain ⟨n,extent,cut⟩ := Option.bind_eq_some_iff.mp rest
  exact ⟨src,n,ys,inputs,extent,cut,(Option.some.inj result).symm⟩

end Columns
end Production.Standard.General.Source.Raw

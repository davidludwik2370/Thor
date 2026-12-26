import P3GeneralSpecDefaults
import P3GeneralServiceCall

namespace Production.Standard.General.Spec.Sorted
open PartC Control Source Source.Sequence.Fold
set_option autoImplicit false
variable {α : Type}

-- Only the pinned native sort schedule (core:slice._smoothsort)
-- chooses pairs and moves elements. It receives the already allocated
-- output slice and a three-way comparison. The two shallow loads are
-- taken before entering the comparison, even if the callback mutates
-- a shared referent. The schedule never receives the original slice.
abbrev Compare (α : Type) := α → α → Term α → Term α → Term α → Term α

structure NativeSort (α : Type) where
  sizeOf : Ground → Nat
  length : α → Nat
  allocate : Ground → Nat → α → Term α
  copyInto : α → α → Term α
  contextAllocator : Term α
  smoothsort : Ground → α → Compare α → Term α
  decode : List α → Option Callee
  truth : List α → Bool

def compares (width length : Nat) := width != 0 && length > 1

def finishCopy (o : NativeSort α) (ty : Ground) (data allocator : α)
    (less : α → α → Term α) : Term α :=
  .bind (o.allocate ty (o.length data) allocator) fun
    | [buf] =>
      let sort := if compares (o.sizeOf ty) (o.length buf) then
        o.smoothsort ty buf (Services.Library.ordering less o.truth)
        else skip
      sequence (o.copyInto buf data) (sequence sort (values [buf]))
    | _ => Choice.bad

-- Use the operand value once captured by the call, not the variable
-- supplying it. Omission and a supplied nil are different cases.
def comparison (o : NativeSort α) (site : Site) (placed : List (Nat × α)) :
    Defaults.Choice → Option (α → α → Term α)
  | .supplied => do
    let less ← placed.lookup 1
    return fun x y => indirect false o.decode (values [less]) site [values [x],values [y]]
  | .demand k => do
    guard (placed.lookup 1).isNone
    return fun x y => invokeAt k site [values [x],values [y]]

def run (o : NativeSort α) (ty : Ground) (site : Site)
    (positions : List (List Nat)) (actuals : List (Term α)) (c : Defaults.Choice) : Term α :=
  collect actuals fun groups =>
    match Application.place positions groups with
    | none => Choice.bad
    | some placed =>
      match placed.lookup 0, comparison o site placed c with
      | some data, some less =>
        match placed.lookup 2 with
        | some a => finishCopy o ty data a less
        | none => .bind o.contextAllocator fun
          | [a] => finishCopy o ty data a less
          | _ => Choice.bad
      | _, _ => Choice.bad

-- This catalogue projects only the installed sorted operation. Other
-- declarations (including a retained source body) use ordinary calls.
-- Input terms already include the conversions selected at each edge.
structure Installed where
  decl : Declaration
  lessDefault : Defaults.Literal
  element : Ground

def meaning (o : NativeSort α) (n : Native) (tags : TypeTokens)
    (facts : ParameterUse.Facts) (table : Callee → Option (Linking.Head Ground))
    (forms : Callee → Option Wiring.Form) (v : Origin.Vocabulary Installed)
    (name : Origin.NameAt) (key : Callee) (site : Site) (i : Installed)
    (call : Invocation) (args : List (List Supply))
    (actuals : List (Term α)) (body : Term α) :=
  Services.Library.selects forms v name key (.inr i) ∧ i.decl.original.key = key ∧
  i.decl.erased = [] ∧ i.decl.original.signature.results = [.slice i.element] ∧
  ∃ data less alloc gs placed c,
    i.decl.original.inputs = [data,less,alloc] ∧
    associate i.decl call = some gs ∧ gs.length = actuals.length ∧
    Application.place (gs.map Group.original) args = some placed ∧
    (∃ x e, placed.lookup 0 = some x ∧ Connect n (.value (some data.param.type)) x e) ∧
    (∀ x, placed.lookup 2 = some x → ∃ e, Connect n (.value (some alloc.param.type)) x e) ∧
    Defaults.atCall n tags facts table i.decl true call args less.binder i.lessDefault [] c ∧
    body = run o i.element site (gs.map Group.original) actuals c

end Production.Standard.General.Spec.Sorted

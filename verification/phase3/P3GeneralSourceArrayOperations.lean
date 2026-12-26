import P3GeneralSourceBuffers
import P3GeneralSourcePrinting
import P3GeneralSourceAddress
import P3GeneralSourceColumns

namespace Production.Standard.General.Source.Raw
open PartC (Site)
open Sequence.Fold Control Resolved.Core
set_option autoImplicit false

namespace Slot

inductive Form where
  | format (data : Print.Recipe)
  | bytes
  | columns (row : Columns.Row)
  | column (row : Columns.Row) (field : Nat)
  | rowAt (row : Columns.Row) (index : Endpoint)
  | rowField (row : Columns.Row) (field : Nat)
  | construct (ty : Ground) (shape : Calls.Shape) (fields : List (Ground × Calls.Field))
  | project (base elem : Ground) (field : Calls.Field)
  | address (elem : Ground) (storage : Calls.Ty)
  | deref (elem : Ground) (storage : Calls.Ty)
  | buffer (op : Buffer)
  | view (op : View)
  | literal (bracket : Bool) (declared : Option Ground)
  | element (n : Nat) (elem idx : Ground) (borrow : Bool) (constant : Option Int)
  | member (n : Nat) (elem : Ground) (neg : Bool)
  | length (n : Nat) (elem : Ground)
  | service (op : Print.Service)

structure Op where
  pos : Site
  form : Form
  hint : Option Ground

def Op.rule (op : Op) : Source.Rule :=
  match op.form with
  | .format _ => .extension "format-fields"
  | .service (.helper ..) => .extension "format-helpers"
  | .service (.console ..) => .inheritOdin .call
  | .bytes => .inheritOdin .operation
  | .columns .. | .column .. | .rowField .. | .construct .. | .project .. => .inheritOdin .representation
  | .buffer (.destroyNumber _) => .extension "number-big"
  | .address .. | .deref .. | .buffer _ => .inheritOdin .operation
  | .view v => v.rule
  | .literal true _ => .extension "expr-array"
  | .literal false _ => .inheritOdin .representation
  | .element .. | .rowAt .. => .bounds .sequence
  | .member .. => .extension "expr-membership"
  | .length .. => .inheritOdin .operation

def Op.query (op : Op) : Bool :=
  match op.form with
  | .length .. => true
  | _ => false

def offset (n : Nat) (native : Bool) (i : Int) : Option Nat :=
  let j := if native then i else Calls.position n i
  if 0 ≤ j ∧ j < n then some j.toNat else none

theorem inRange {n native i j} (ok : offset n native i = some j) : j < n := by
  unfold offset at ok
  generalize (if native then i else Calls.position n i) = k at ok
  dsimp only at ok
  split at ok
  · cases ok
    omega
  · contradiction

-- A bracket literal uses the expected element type in preference
-- to the first element's default. Only empty braces can zero-fill.
def Op.ports (op : Op) (want : Wiring.Pack) (sites : List Site) (native : Bool) :
    Option (List (Site × Wiring.Pack)) := do
  if let .buffer b := op.form then return ← b.ports want sites
  let [(ty,role)] := want | none
  let v := fun (t : Ground) => [(t,Wiring.Role.value)]
  let inputs ← match op.form with
    | .service op => do
      guard (role == .value && ty == op.output)
      if let .helper f _ := op then guard (sites == f.sites)
      pure (op.inputs.map fun ts => ts.map fun t => (t,Wiring.Role.value))
    | .format r => do
      guard (role == .value && ty == .native "string")
      pure (r.types.map v)
    | .bytes => do
      guard (role == .value && ty == .native "int")
      pure [v (.native "string")]
    | .columns row => do
      guard (role == .value && ty == Columns.type row)
      pure (row.map fun f => v (.slice f.2))
    | .column row i => do
      let (_,elem) ← row[i]?
      guard (role == .value && ty == .slice elem)
      pure [v (Columns.type row)]
    | .rowField row i => do
      let (_,elem) ← row[i]?
      guard (role == .value && ty == elem)
      pure [v (Columns.element row)]
    | .rowAt row idx => do
      guard (role == .value && ty == Columns.element row && idx.accepts)
      guard (!native || idx.constant.all (· ≥ 0))
      pure [v (Columns.type row),v idx.type]
    | .construct declared _ fields => do
      guard (role = .value ∧ declared = ty)
      pure (fields.map fun f => v f.1)
    | .project base elem _ => do
      guard (elem == ty)
      match role with
      | .value | .place true _ => pure [[(base,role)]]
      | _ => none
    | .address elem _ => do
      guard (role == .value && ty == .pointer false elem)
      pure [[(elem,.place true true)]]
    | .deref elem _ => do
      guard (ty == elem)
      match role with
      | .value | .place true _ => pure [v (.pointer false elem)]
      | _ => none
    | .buffer _ => none
    | .view v => v.inputs ty role native
    | .literal bracket declared => do
      let .fixed n elem := ty | none
      guard (role = .value ∧ (declared = none ∨ declared = some ty))
      guard (sites.length = n ∨ (bracket = false ∧ sites = []))
      let _ ← inlineType elem
      pure (List.replicate sites.length (v elem))
    | .element n elem idx borrow known => do
      guard (ty = elem)
      guard (Scalars.integralType (← Body.reprOf idx))
      if let some i := known then guard (offset n native i).isSome
      let base ← match role with
        | .value => some (if borrow then Wiring.Role.place true false else .value)
        | .place true w => if borrow then some (.place true w) else none
        | _ => none
      pure [[(.fixed n elem,base)],v idx]
    | .member n elem _ => do
      guard (role = .value ∧ ty = ScalarOp.boolean)
      let _ ← Body.reprOf elem
      pure [v elem,v (.fixed n elem)]
    | .length n elem => do
      guard (role = .value ∧ ty = .native "int")
      pure [v (.fixed n elem)]
  guard (sites.length = inputs.length)
  return sites.zip inputs

def fetch (p : Site) (elem : Ground) (role : Wiring.Role) (base : Item) (i : Nat) : Term Item :=
  let bad := Resolved.malformed "array projection"
  match base,role with
  | .array xs,.value => match xs[i]? with
    | some x => values [x]
    | none => bad
  | .backing w,_ =>
    let writable := match role with | .place true w' => w' || w.mutable | _ => false
    match ofType elem with
    | none => bad
    | some s => match s.child w i writable with
      | none => bad
      | some part =>
        let cell := s.atWindow part
        match role with
        | .value => read p elem cell
        | .place true _ => values [cell]
        | _ => bad
  | _,_ => bad

-- A by-value row is assembled at the moment it is read, both in
-- a loop and in a subscript. No eager snapshot of the entire view.
def loadRow (p : Site) (row : Columns.Row) (base : Item) (i : Nat) : Term Item :=
  let bad := Resolved.malformed "zip columns"
  match base with
  | .array xs =>
    match Columns.gather row xs with
    | none => bad
    | some cols =>
      let reads := (row.zip cols).map fun ((_,elem),(_,col)) =>
        fetch p elem .value (.backing col.backing) i
      .bind (Control.ordered reads) fun items => values [.array items]
  | _ => bad

-- Every element is already a value. The same primitive equality
-- decides a runtime search and a known compile-time branch.
def contains (p : Site) (x : Item) (neg : Bool) : List Item → Option Item
  | [] => some (.data (.flag neg))
  | y::ys => do
    let .finish (.normal [.data (.flag yes)]) := operations.prim p (.binary .eq) [x,y] | none
    if yes then return .data (.flag (!neg)) else contains p x neg ys

-- The evaluated slice is a captured header. Membership reads elements
-- in logical order and can stop after the first equal value.
def search (p : Site) (x : Item) (neg : Bool) (elem : Ground) (w : Window) :
    Nat → Nat → Term Item
  | _,0 => values [.data (.flag neg)]
  | i,n+1 => .bind (fetch p elem .value (.backing w) i) fun
    | [y] =>
      match contains p x neg [y] with
      | some (.data (.flag answer)) =>
        if answer != neg then values [.data (.flag answer)] else search p x neg elem w (i+1) n
      | _ => Resolved.malformed "slice comparison"
    | _ => Resolved.malformed "slice element"

def View.run (v : View) (p : Site) (owner : Mixed.Owner) (checked : Bool)
    (role : Wiring.Role) (xs : List Item) : Term Item :=
  let bad := Resolved.malformed "slice operands"
  match v,xs with
  | .range _ elem l h,base::bounds => match region elem base with
    | some a => access p owner checked (.range l.isSome h.isSome) a bounds fun w =>
      values [.data (.view w)]
    | none => bad
  | .item elem _,[base,key] => match region elem base with
    | some a => access p owner checked .item a [key] fun w =>
      fetch p elem role (.backing w) 0
    | none => bad
  | .length elem,[base] => match region elem base with
    | some a => values [.data (.number (BitVec.ofNat 64 a.count))]
    | none => bad
  | .member elem neg,[x,base] => match region elem base with
    | some a => search p x neg elem a.backing 0 a.count
    | none => bad
  | _,_ => bad

-- A fixed field is stored as inline bytes. Preserve its window in
-- place context and cross the record boundary only for value copies.
def fieldImage : (Ground × Calls.Field) × Item → Option Item
  | ((.fixed ..,f),x) => do
    let bs ← image x
    guard (bs.length == f.ty.width)
    return .data (.record ⟨f.ty.native,bs,[]⟩)
  | (_,x) => some x

def fieldResult (elem : Ground) (result : Term Item) : Term Item :=
  match elem with
  | .fixed .. => .bind result fun
    | [.cell _ w] => values [.backing w]
    | [.data (.record raw)] =>
      match (ofType elem).bind (·.decode raw.bits) with
      | some x => if raw.references.isEmpty then values [x] else Resolved.malformed "array references"
      | none => Resolved.malformed "array field bytes"
    | _ => Resolved.malformed "array field"
  | _ => result

def Op.run (op : Op) (want : Wiring.Pack) (owner : Mixed.Owner) (checked : Bool)
    (args : List (Term Item)) : Term Item :=
  let p := op.pos
  let bad := Resolved.malformed "array operands"
  match op.form with
  | .format r => Print.render p r args
  | .service op => Print.Service.run p args op
  | .bytes => .bind (Control.ordered args) (operations.prim p .length)
  | .length n _ => values [.data (.number (BitVec.ofNat 64 n))]
  | _ => .bind (Control.ordered args) fun xs =>
    match op.form,want,xs with
    | .columns row,[(_,.value)],_ =>
      match Columns.capture row xs with
      | some value => values [value]
      | none => bad
    | .rowAt row _,[(_,.value)],[base,key] =>
      match owner,Columns.count row base,Scalars.integralValue key with
      | .subscript .sequence mode,some n,some (_,i) =>
        match offset n (mode == .native) i with
        | some j => loadRow p row base j
        | none => if checked then trap p "bounds"
          else .action (.opaque p none (Resolved.malformed "unchecked row index"))
      | _,_,_ => bad
    | .column _ i,[(_,.value)],[.array cols] | .rowField _ i,[(_,.value)],[.array cols] =>
      match cols[i]? with
      | some col => values [col]
      | none => bad
    | .construct _ shape fields,[(_,.value)],_ =>
      if fields.length != xs.length then bad else
      match (fields.zip xs).mapM fieldImage with
      | some ys => operations.prim p (.record shape (fields.map Prod.snd)) ys
      | none => bad
    | .project (.fixed n _) elem f,[(_,role)],[x] =>
      let width := f.ty.width
      if width > 0 && f.offset % width == 0 && f.offset / width < n then
        fetch p elem role x (f.offset / width)
      else bad
    | .project _ elem f,[(_,.value)],[x] => fieldResult elem (operations.prim p (.field f false) [x])
    | .project _ elem f,[(_,.place true _)],[x] => fieldResult elem (operations.prim p (.fieldPlace f) [x])
    | .address _ t,[(_,.value)],[x] => takeAddress t x
    | .deref elem t,[(_,role)],[.data (.record raw)] => dereference p t role raw elem
    | .buffer b,_,_ => b.run p xs
    | .view v,[(_,role)],_ => v.run p owner checked role xs
    | .literal false _,[(ty,_)],[] =>
      match (ofType ty).bind fun s => Fixed.zero s.abi with
      | some x => values [x]
      | none => bad
    | .literal ..,_,_ => values [.array xs]
    | .element n elem ..,[(_,role)],[base,key] =>
      match owner,Scalars.integralValue key with
      | .subscript .sequence how,some (_,i) =>
        match offset n (how == .native) i with
        | some j => fetch p elem role base j
        | none => if checked then trap p "bounds"
          else .action (.opaque p none (Resolved.malformed "unchecked array index"))
      | _,_ => bad
    | .member _ _ neg,_,[x,.array ys] => match contains p x neg ys with
      | some hit => values [hit]
      | none => bad
    | _,_,_ => bad

theorem unevaluated (p n e hint want owner checked args) :
    Op.run ⟨p,.length n e,hint⟩ want owner checked args =
      values [.data (.number (BitVec.ofNat 64 n))] := rfl

end Slot
end Production.Standard.General.Source.Raw

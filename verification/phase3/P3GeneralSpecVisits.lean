import P3GeneralSpecBindings
import P3GeneralIteration
import P3GeneralServiceCall

namespace Production.Standard.General.Spec.Visits
open PartC Control Source
set_option autoImplicit false

-- Entry fixes one source handle. Count and element selection need
-- separate rules. A copy of a slice copies neither the elements nor a
-- pointer to its original header. The pointer-to-slice case in Odin
-- keeps a live count but takes the data pointer at entry.
inductive Count where
  | fixed (n : Nat) | saved | current
  deriving DecidableEq

inductive Base where
  | inlineCopy | inlinePlace | savedBacking | currentBacking
  deriving DecidableEq

structure Domain where
  elem : Ground
  kind : Iteration.Source
  count : Count
  base : Base

def domain (n : Native) (source : Ground) (addressable : Bool) : Option Domain :=
  let (t,ptr) := match underlying n source with
    | .pointer false target => (underlying n target,true)
    | x => (x,false)
  let lives := ptr || addressable
  let root := if lives then Base.inlinePlace else .inlineCopy
  let changing := if lives then Count.current else .saved
  match t with
  | .fixed len el => some ⟨el,.array len,.fixed len,root⟩
  | .slice el => some ⟨el,.slice,if ptr then .current else .saved,.savedBacking⟩
  | .dynamic el =>
    some ⟨el,.dynamic,changing,if lives then .currentBacking else .savedBacking⟩
  | .aggregate "fixed-capacity" [("len",.native "int"),("storage",.fixed _ el)] =>
    some ⟨el,.inlineDynamic,changing,root⟩
  | .aggregate "soa[]" fields =>
    some ⟨.aggregate "soa.row" fields,.slice,.saved,
      if lives then .currentBacking else .savedBacking⟩
  | _ => none

-- For numeric ranges retain the native range rule (including unit
-- stepping, re-evaluation and precision). An annotation gives context
-- to untyped bounds, never an implicit cast between two concrete types.
def rangeBound (n : Native) (t : Ground) (x : Supply) (e : Edge) :=
  Connect n (.value (some t)) x e ∧
    match x with
    | .typed s _ => s = t
    | .untyped _ => True

inductive Element where
  | omitted | value | reference
  deriving DecidableEq

structure IndexLoop where
  label : Site
  annotation : Site
  index : Numeric
  reverse : Bool
  element : Element

-- A whole-array projection needs a writable place. Headers and
-- referents are distinct. For a pointer source, rights are those of
-- the dereferenced location, not restrictions on rebinding the pointer.
def canRefer (d : Domain) (rights : Authority) : Prop :=
  match d.base with
  | .inlineCopy => False
  | .inlinePlace => rights [] = none ∧ ∀ i, rights [.item i] = none
  | .savedBacking | .currentBacking =>
      rights [.backing] = none ∧ ∀ i, rights [.backing,.item i] = none

def admitted (n : Native) (decl : IndexLoop) (source : Ground) (role : Wiring.Role)
    (rights : Authority) (d : Domain) :=
  (role = .value ∨ role = .constant ∨ ∃ a w, role = .place a w) ∧
  domain n source (match role with | .place true _ => true | _ => false) = some d ∧
  n.integerLayout decl.index.identity = some decl.index.format ∧
  Iteration.indexable decl.index.format d.kind ∧
  (decl.element = .reference → canRefer d rights ∧
    (d.base = .inlinePlace → role = .place true true ∨
      ∃ t, underlying n source = .pointer false t))

-- An ordinal counts completed iterations, not the narrowed loop variable.
-- The reverse traversal takes its upper bound once. A forward dynamic
-- traversal reads the header again even when the previous visit was
-- originally last. No finite list of future visits is assumed.
def indexAt (count : Count) (reverse : Bool) (entry now ordinal : Nat) : Option Nat :=
  let len := match count with
    | .fixed n => n
    | .saved => entry
    | .current => if reverse then entry else now
  if ordinal < len then some (if reverse then len - (ordinal+1) else ordinal) else none

variable {α : Type}
-- The saved representation includes the original allocation generation.
-- Only a live base reads a new backing after relocation. Reference and
-- value visits operate on exactly the same address. A blank element
-- performs no load. The loop index is bound as an immutable value.
structure Capture (α : Type) where
  original : α
  length : Nat

def baseAt (x : Capture α) (current : α) : Base → α
  | .inlineCopy | .savedBacking => x.original
  | .inlinePlace | .currentBacking => current

def turn (d : Domain) (l : IndexLoop) (saved : Capture α)
    (now : Capture α) (ordinal : Nat) (item : α → Nat → Bool → Term α)
    (body : Number l.index → List α → Nat → Term α) : Option (Term α) := do
  let i ← indexAt d.count l.reverse saved.length now.length ordinal
  return Iteration.narrow l.annotation l.index i fun k =>
    let fetch := match l.element with
      | .omitted => skip
      | mode => item (baseAt saved now.original d.base) i (mode == .reference)
    declare fetch (body k)

-- Native operations on the range header and the private Odin loop
-- counter. The counter starts at zero and increments once in the post
-- clause. It is never the (possibly much narrower) user's index.
-- Read a fresh header only for fields that are live.
structure RangeOps (α : Type) where
  header : α → Term α
  decode : List α → Option (Capture α)
  newCounter : Term α
  counter : α → Term α
  ordinal : List α → Option Nat
  increment : α → Term α
  item : α → Nat → Bool → Term α

def refresh (d : Domain) (l : IndexLoop) :=
  d.base == .currentBacking || d.base == .inlinePlace ||
    (d.count == .current && !l.reverse)

-- The source is evaluated once. Advancing on normal completion or
-- continue, unwinding, terminal events and divergence are those of
-- the common loop. A missing visit is a break, never a narrowing trap.
def traversal (ops : RangeOps α) (d : Domain) (l : IndexLoop)
    (source : Term α) (body : Number l.index → List α → Nat → Term α) : Term α :=
  .bind source fun
    | [handle] =>
      let read := fun (next : Capture α → Term α) =>
        Term.bind (ops.header handle) fun vs =>
          match ops.decode vs with
          | none => Choice.bad
          | some x => next x
      read fun saved => .bind ops.newCounter fun
        | [cell] =>
          let visit := Term.bind (ops.counter cell) fun vs =>
            match ops.ordinal vs with
            | none => Choice.bad
            | some i =>
              let get := fun now =>
                (turn d l saved now i ops.item body).getD (.finish (.leave l.label l.label))
              if refresh d l then read get else get saved
          .loop l.label visit (ops.increment cell)
        | _ => Choice.bad
    | _ => Choice.bad

end Production.Standard.General.Spec.Visits

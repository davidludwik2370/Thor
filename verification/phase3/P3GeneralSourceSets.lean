import P3GeneralSourceGatherEntries
import P3GeneralSourceAssignment

namespace Production.Standard.General.Source.Raw.Sets
open ThorFrontParse (Tree)
open Body Resolved.Core Control Equations
set_option autoImplicit false

inductive Action where
  | literal
  | contains (negative : Bool)
  | equals (negative : Bool)
  | change (remove : Bool)
  | combine (op : Table.Op) (inPlace : Bool)
  deriving DecidableEq

def algebra : String → Option Table.Op
  | "|" => some .union
  | "&" => some .intersection
  | "-" => some .difference
  | "~" => some .symmetric
  | _ => none

structure Plan (c : Context) where
  element : Ground
  action : Action
  args : List (Piece c)

-- Select by the operand types, preserving the ordinary Odin rules on
-- all other types. Only the target of an update needs a writable place.
def read (c : Context) (env : Lexical) (t : Tree) : Option (Plan c) := do
  let value := fun (a : Tree) (ty : Ground) => do
    place c (site c.unit a) (← expression c env a) [(ty,.value)]
  let tree := Opt.ungroup t
  let op := (header tree).op
  match (header tree).kind with
  | "Compound" =>
    let ty ← child tree "type"
    let .set e ← Slot.localType c.src c.answers c.unit env.frames env.value env.atUse ty | none
    let elements ← group tree "elems"
    guard (elements.all fun x => (header x).kind != "FieldValue")
    return ⟨e,.literal,← elements.mapM (value · e)⟩
  | "Binary" =>
    let x ← child tree "left"
    let y ← child tree "right"
    let right ← expression c env y
    let .set e ← right.known | none
    let b ← place c (site c.unit y) right [(.set e,.value)]
    if op == "in" || op == "not_in" then
      return ⟨e,.contains (op == "not_in"),[← value x e,b]⟩
    let a ← value x (.set e)
    if op == "==" || op == "!=" then return ⟨e,.equals (op == "!="),[a,b]⟩
    return ⟨e,.combine (← algebra op) false,[a,b]⟩
  | "Assignment" =>
    let [x] ← group tree "lhs" | none
    let [y] ← group tree "rhs" | none
    let (.set e,a) ← Body.destination c env x | none
    let arg ← expression c env y
    if op == "+=" || (op == "-=" && arg.known != some (.set e)) then
      let b ← place c (site c.unit y) arg [(e,.value)]
      return ⟨e,.change (op == "-="),[a,b]⟩
    guard (op.endsWith "=")
    let kind ← algebra (op.dropEnd 1).toString
    let b ← place c (site c.unit y) arg [(.set e,.value)]
    return ⟨e,.combine kind true,[a,b]⟩
  | _ => none

variable {c : Context}

def Plan.terms (x : Plan c) (env : Layout.Activation Item) : Term Item :=
  Control.ordered (x.args.map fun a => Layout.instantiate a.code env)

-- A table receives a header copy of each new key. The comparison
-- comes from the native key type at this heap. In particular, distinct
-- live headers may compare equal even when their allocations differ.
variable {e : Gather.Layout}
abbrev Key (e : Gather.Layout) := Gather.Element e
abbrev Compare (e : Gather.Layout) := Key e → Key e → Bool

def literal (same : Compare e) (xs : List (Key e)) : List (Key e) :=
  Gather.emit (.set : Gather.Target (.single e)) same [] xs

def change (same : Compare e) (remove : Bool) (xs : List (Key e)) (x : Key e) :=
  if remove then Table.Native.remove ⟨same,false⟩ x xs
  else Table.Native.insert ⟨same,false⟩ x.copy xs

-- Snapshot complete lists before the operation. A shared target
-- therefore cannot invalidate the iteration used by -=, &= or ~=.
def combine (same : Compare e) (op : Table.Op) (inPlace : Bool) (xs ys out : List (Key e)) :=
  Table.Native.combine ⟨same,false⟩
    (if inPlace then xs else xs.map Gather.Element.copy)
    (ys.map Gather.Element.copy) out inPlace op

inductive Result (e : Gather.Layout) where
  | test (yes : Bool)
  | fresh (xs : List (Key e))
  | write (location : Item) (xs : List (Key e))

-- The reader must describe the original header at a value operand
-- and the current table at a place. The latter is read after the
-- arguments have run. Allocation and release are separate heap actions.
structure Reading (e : Gather.Layout) where
  repr : Gather.Reading Item (.single e)
  atPlace : Heap → Item → Option (List (Key e))
  compare : Heap → Compare e

def result (r : Reading e) (h : Heap) (what : Action) (args : List Item) (out : Result e) : Prop :=
  let same := r.compare h
  let readKey := r.repr.element e
  let left := r.repr.contents h
  match what,args,out with
  | .literal,vs,.fresh xs =>
    ∃ keys, vs.mapM readKey = some keys ∧ xs.Perm (literal same keys)
  | .contains neg,[v,x],.test bit =>
    ∃ key a, readKey v = some key ∧ left x = some a ∧
      bit = (Table.Native.found ⟨same,false⟩ key a != neg)
  | .equals neg,[x,y],.test bit =>
    ∃ a b, left x = some a ∧ left y = some b ∧
      bit = (Table.Native.equal ⟨same,false⟩ a b != neg)
  | .change remove,[p,v],.write addr xs =>
    addr = p ∧ ∃ a key, r.atPlace h p = some a ∧ readKey v = some key ∧
      xs.Perm (change same remove a key)
  | .combine op true,[p,y],.write addr xs =>
    addr = p ∧ ∃ a b, r.atPlace h p = some a ∧ left y = some b ∧ combine same op true a b xs
  | .combine op false,[x,y],.fresh xs =>
    ∃ a b, left x = some a ∧ left y = some b ∧ combine same op false a b xs
  | _,_,_ => False

def Meaning (r : Reading e) (c : Context) (env : Lexical) (t : Tree)
    (activation : Layout.Activation Item) (p : Project Item) (h : Heap) (i : Nat)
    (effects : List PartC.Effect) (out : Result e) (g : Heap) (j : Nat) :=
  ∃ plan vs, read c env t = some plan ∧ e.source = plan.element ∧
    Runs p (plan.terms activation) h i effects (.normal vs) g j ∧ result r g plan.action vs out

theorem duplicate {same : Compare e} {old new : Key e} (xs)
    (equal : same new.copy old = true) :
    change same false (old :: xs) new = old :: xs := by
  simp [change,Table.Native.insert,equal]

theorem borrowed (same : Compare e) (x : Key e) (h i) :
    change same false [] x = [x.copy] ∧ (x.copy.current h i ↔ x.current h i) :=
  ⟨rfl,(Gather.copyLaw x).2.2.1 h i⟩

-- A fresh result can supply the next collection only through the
-- actual backing at that point. Reordering is fine. Substituting
-- equal text from a different allocation would change the rows.
theorem reentered {r : Reading e} {h base xs stored order steps} {d : Collection.Extra c}
    (holds : Gather.Holds r.repr .set h base xs)
    (native : Collection.entries r.repr .set h d.ty base stored)
    (seen : Collection.enumerated d stored order steps) :
    (order.map (Gather.direct r.repr.element (.single e))).Perm (xs.map some) :=
  Collection.fromTable holds native seen

theorem singleton {r : Reading e} {h v xs} {x : Key e}
    (seen : r.repr.element e v = some x)
    (ok : result r h .literal [v] (.fresh xs)) :
    xs = [x.copy] := by
  obtain ⟨keys,reading,contents⟩ := ok
  have eq : [v].mapM (r.repr.element e) = some [x] := by
    rw [List.mapM_cons,seen]
    rfl
  cases Option.some.inj (reading.symm.trans eq)
  change List.Perm xs [x.copy] at contents
  simpa using contents


end Production.Standard.General.Source.Raw.Sets

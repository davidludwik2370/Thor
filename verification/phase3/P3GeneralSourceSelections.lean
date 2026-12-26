import P3GeneralSourceOptional
import P3GeneralSourceArrayOperations

/- Infer a single result partition for each written operand. A nested
   call remains one operand even when it later supplies several slots. -/
namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold
set_option autoImplicit false

inductive Operand where
  | exact (x : Constant)
  | compute (op : ScalarOp.OperationAt) (sites : List Site) (args : List Operand)
  | series (op : Slot.Op) (sites : List Site) (args : List Operand)
  | unwrap (policy : Opt.Shape) (source : Operand) (extra : List Operand)
  | choice (layout : Body.Switch.Shape) (args paths : List Operand)
  | input (key : Callee) (type : Ground)
  | call (c : Direct) (args : List Operand)
  -- The interface determines routing. The program supplies a target
  -- expression, not the name of a procedure selected by the type fold.
  | dispatch (checked : Bool) (view : Direct) (possible : List (Linking.Head Ground))
      (target : Operand) (args : List Operand)
  | directive (atUse : Site) (force : Bool) (term : Operand)

namespace Operand

def width : Operand → Nat
  | .series ⟨_,.buffer b,_⟩ .. => b.output.toList.length
  | .exact _ | .input .. | .compute .. | .series .. => 1
  | .unwrap s .. => s.payload.length
  | .choice sl .. => sl.preferred.length
  | .dispatch _ c .. | .call c _ => c.head.outputs.length
  | .directive _ _ x => width x

def scalar : Operand → Option Constant
  | .exact x => some x
  | _ => none

def known : Operand → Option Ground
  | .exact x => x.type?
  | .unwrap s .. => match s.payload with
    | [ty] => some ty
    | _ => none
  | .choice sl .. => match sl.preferred with
    | [ty] => some ty
    | _ => none
  | .input _ ty => some ty
  | .compute op .. => some op.output
  | .series op .. => op.hint
  | .directive _ _ x => known x
  | .dispatch _ c .. | .call c _ => match c.output with
    | [(t,.value)] => some t
    | _ => none

def inferred : Operand → Option (List Ground)
  | .exact x => some [x.defaultType]
  | .directive _ _ x => inferred x
  | .unwrap s .. => some s.payload
  | .choice sl .. => some sl.preferred
  | .dispatch _ f .. | .call f _ => some f.head.signature.results
  | x => x.known.map List.singleton

-- A projection retains its lexical root. Indirect write permission
-- belongs to the backing, independently of that binding.
def root? : Operand → Option Callee
  | .input key _ => some key
  | .series ⟨_,.element ..,_⟩ _ (x::_)
  | .series ⟨_,.deref ..,_⟩ _ (x::_)
  | .series ⟨_,.project ..,_⟩ _ (x::_) => root? x
  | _ => none

-- Slice elements can be assigned without permission to replace
-- the header. The access check follows the value back to its source.
def indirect : Operand → Bool
  | .series ⟨_,.view (.item ..),_⟩ .. | .series ⟨_,.deref ..,_⟩ .. => true
  | .series ⟨_,.project ..,_⟩ _ (x::_)
  | .series ⟨_,.element ..,_⟩ _ (x::_) => indirect x
  | _ => false

def addressable (x : Operand) := x.root?.isSome || x.indirect

end Operand

namespace Body.Switch
open Production.Standard.General.Choice Resolved.Core Control

structure Subject where
  ty : Ground
  atUse : Site
  expr : Option Operand

def typedSubject (u : Frontend.Unit) (t : Tree) (op : Operand) : Option Subject := do
  let [ty] ← op.inferred | none
  guard (ty == ScalarOp.boolean || ScalarOp.number ty)
  return ⟨ty,site u t,some op⟩

def connective (p : Site) (both : Bool) (a b : Operand) :=
  let ty := ScalarOp.boolean
  Operand.compute ⟨p,.logic both,[ty,ty],ty⟩ [p,p] [a,b]

def test (p : Site) (ty : Ground) (r : Relation) (a b : Operand) :=
  Operand.compute ⟨p,.strict (.binary (operation r)),[ty,ty],ScalarOp.boolean⟩ [p,p] [a,b]

structure Label where
  kind : Kind
  terms : List (Site × Operand)
  hit : Operand

def readLabel (unit : Frontend.Unit) (read : Tree → Option Operand) (s : Subject) (t : Tree) : Option Label := do
  let p := site unit t
  let r := header t
  let some x := s.expr | do
    let y ← read t
    return ⟨.condition,[(p,y)],y⟩
  if r.kind == "Binary" && ["..=","..<"].contains r.op then
    guard (ScalarOp.number s.ty)
    let a ← child t "left"
    let b ← child t "right"
    let lo ← read a
    let hi ← read b
    let inc := r.op == "..="
    return ⟨.bounds inc,[(site unit a,lo),(site unit b,hi)],
      connective p true (test p s.ty .le lo x) (test p s.ty (if inc then .le else .lt) x hi)⟩
  let (rel,u) ← if r.kind == "CaseComparison" then do
      let rel ← relation r.op
      guard (rel == .ne || ScalarOp.number s.ty)
      pure (rel,← child t "expr")
    else pure (Relation.eq,t)
  let y ← read u
  return ⟨.compare rel,[(site unit u,y)],test p s.ty rel x y⟩

-- Reject overlaps of ordinary literal ranges after conversion. A
-- comparison prefix is ordered, so overlap with it is intentional.
structure Extent where
  lo : Item
  hi : Item
  inclusive : Bool

def extent (s : Subject) (l : Label) : Option Extent := do
  match l.kind,l.terms with
  | .compare .eq,[(_, .exact x)] =>
    let v ← x.asType s.ty
    return ⟨v,v,true⟩
  | .bounds b,[(_, .exact x),(_, .exact y)] =>
    return ⟨← x.asType s.ty,← y.asType s.ty,b⟩
  | _,_ => none

def before (d : Domain Item) (x y : Extent) :=
  d.test (if x.inclusive then .lt else .le) x.hi y.lo

def distinct (s : Subject) (xs : List Label) :=
  let d := domain s.atUse
  let es := xs.filterMap (extent s)
  if s.ty == ScalarOp.boolean then
    es.zipIdx.all fun (e,i) => (es.take i).all fun z => !d.test .eq z.lo e.lo
  else es.all (fun e => d.test (if e.inclusive then .le else .lt) e.lo e.hi) &&
    es.zipIdx.all fun (e,i) => (es.take i).all fun z => before d z e || before d e z

def bit (b : Bool) := Operand.exact (.literal (.flag b))

-- These predicates govern staging only. The runtime selector is a
-- single child of dispatch, irrespective of the number of labels.
def matchAny (p : Site) (ls : List Label) :=
  ls.foldr (fun l acc => connective p false l.hit acc) (bit false)

def negate (p : Site) (x : Operand) :=
  Operand.compute ⟨p,.strict .negate,[ScalarOp.boolean],ScalarOp.boolean⟩ [p] [x]

def matchRow (p : Site) (all : List Label) (prior : Operand) (ls : List Label) :=
  if ls.isEmpty then negate p (matchAny p all)
  else connective p true (negate p prior) (matchAny p ls)

end Body.Switch
end Production.Standard.General.Source.Raw

import P3GeneralSourceRest
import P3GeneralSourceLayout

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree)
open Sequence.Fold Resolved.Core
set_option autoImplicit false

-- The type reader, evaluated form and compound assignment must all
-- refuse a known zero divisor. Runtime division keeps the ordinary
-- scalar rule, including truncation toward zero.
def binaryAt (p : Site) (op : String) (ty : Ground) (rhs : Option Constant) :
    Option ScalarOp.OperationAt := do
  let selected ← ScalarOp.binary p op ty
  if let .strict (.scalar (.calculate key)) := selected.action then
    if key == "/" || key == "%" then
      if let some x := rhs then
        let (_,denominator) ← Scalars.integralValue (← x.asType ty)
        guard (denominator != 0)
  return selected

-- Choose the scalar operation once for both evaluated expressions
-- and their type-only counterparts. The caller still checks its ports.
def scalarForm {α : Type} (known : α → Option Ground) (scalar : α → Option Constant)
    (u : Frontend.Unit)
    (t : Tree) (xs : Parts (Option α)) : Option (ScalarOp.OperationAt × List Site × List α) := do
  let p := site u t
  let atRole := fun label => (child t label).map (site u)
  match (header t).kind with
  | "Unary" =>
    let arg ← role t xs "expr"
    let op ← ScalarOp.unary p (header t).op (← known arg)
    return (op,[← atRole "expr"],[arg])
  | "Binary" =>
    let a ← role t xs "left"
    let b ← role t xs "right"
    let op ← binaryAt p (header t).op (← known a <|> known b) (scalar b)
    return (op,[← atRole "left",← atRole "right"],[a,b])
  | "Ternary" =>
    let test ← role t xs "cond"
    let a ← role t xs "x"
    let b ← role t xs "y"
    let ty ← known a <|> known b
    let op := ScalarOp.OperationAt.mk p .select [ScalarOp.boolean,ty,ty] ty
    return (op,[← atRole "cond",← atRole "x",← atRole "y"],[test,a,b])
  | _ => none

-- A callable type determines the ports, but does not say what the
-- caller may name them. Preserve the selected interface separately
-- from the declaration that supplies the code.
structure CallbackBinding where
  -- A runtime port can supply names and defaults without fixing any
  -- particular procedure. In that case its target must be read at use.
  target : Option Site
  pureFn : Bool
  parameters : List (String × Site)
  results : List (Option (String × Site))
  defaults : List Site
  -- A lifted literal keeps the declaration's inferred witnesses. The
  -- lexical site alone does not identify a specialized callback.
  instanceKey : Substitution := []
  deriving DecidableEq

-- A value parameter is identified by its declared type and canonical
-- contents. Reuse the host scalar representation and require an exact
-- round trip. String parameters carry bytes, never a runtime header.
namespace ScalarInput

def read (v : PartC.Value) : Option Item := do
  if v.ty == "string" then return .data (← Calls.decode (.info .text) v)
  let k ← Constant.restore v
  k.asType (.native v.ty)

-- Compare only payloads that have a scalar representation. No
-- general equality on closures, runtime stores or heap items is needed.
private def agrees (x y : Item) : Option (PLift (x = y)) :=
  match x,y with
  | .data (.number a),.data (.number b) =>
    if h : a = b then some ⟨by rw [h]⟩ else none
  | .data (.flag a),.data (.flag b) =>
    if h : a = b then some ⟨by rw [h]⟩ else none
  | .data (.record a),.data (.record b) =>
    if h : a = b then some ⟨by rw [h]⟩ else none
  | .nativeWord w a,.nativeWord t b =>
    if h : w = t ∧ a = b then some ⟨by rw [h.1,h.2]⟩ else none
  | .floating ⟨w,a,s,d,_⟩,.floating ⟨t,b,r,e,_⟩ =>
    if h : w = t ∧ a = b ∧ s = r ∧ d = e then some ⟨by
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      rfl⟩ else none
  | .big a,.big b => if h : a = b then some ⟨by rw [h]⟩ else none
  | _,_ => none

def bind (ty : Ground) (c : Constant) : Option PartC.Value := do
  let x ← c.asType ty
  let [v] := Early.encode [x] | none
  guard (ty == .native v.ty && v.references.isEmpty)
  let _ ← agrees (← read v) x
  return v

theorem exactValue {ty c v} (ok : bind ty c = some v) :
    ty = .native v.ty ∧ v.references = [] ∧ ∃ x, c.asType ty = some x ∧ read v = some x := by
  unfold bind at ok
  obtain ⟨x,matchArg,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  · simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,valid,y,back,⟨rfl⟩,_,rfl⟩ := ok
    simp [guard] at valid
    exact ⟨valid.1,valid.2,_,matchArg,back⟩
  · contradiction

def constant (v : PartC.Value) : Option Constant :=
  (read v).map (.typed (.native v.ty))

end ScalarInput

-- Specialization metadata is carried by the edge, not recovered by
-- guessing types from the output of an activation. Keep the binders
-- themselves so equal spellings from different scopes cannot coincide.
structure Specialization where
  types : List (Site × Ground)
  fixed : List (Site × CallbackBinding)
  erased : List Nat
  values : List (Site × PartC.Value)
  deriving DecidableEq

-- Static selection is distinct from execution. A query may require a
-- specialized body even though no call is made and no argument runs.
structure StaticUse (α : Type) where
  atUse : Site
  provider : Linking.Head Ground
  transfers : List Equations.Layout.Transfer := []
  request : Option α := none

-- A direct monomorphic call with runtime actuals. The selector has
-- already determined the provider. No second name search at the caller.
structure Direct where
  atCall : Site
  atName : Site
  head : Linking.Head Ground
  written : List (Site × List Nat)
  omitted : List (Nat × Item)
  selection : Option Specialization := none
  bundle : Option Rest.Bundle := none
  -- Per-use references are not part of the specialization key.
  constantReads : List (Site × Site) := []
  indirect : Bool := false
  headerNotes : List (StaticUse Direct) := []

abbrev Types.Mention := StaticUse Direct

namespace Direct

def nameSite (u : Frontend.Unit) (f : Tree) :=
  site u ((child f "field").getD f)

def argument (u : Frontend.Unit) (x : Tree) (width : Nat) : Option (Site × Argument) := do
  let (label,expr) ← if (header x).kind == "FieldValue" then do
      let field ← child x "field"
      guard ((header field).kind == "Ident")
      pure (some (header field).name,← child x "value")
    else pure (none,x)
  return (site u expr,⟨label,← spelling u expr,List.replicate width none⟩)

-- Receive one width per source operand, before placing or flattening
-- the results. Ordinary defaults are already values in the defining
-- scope. Only unoccupied slots receive them.
def route (u : Frontend.Unit) (t f : Tree) (widths : List Nat)
    (head : Linking.Head Ground) (fills : List (Site × Item)) : Option Direct := do
  let defaults ← (Rest.defaults head fills).mapM fun (key,x) => do
    let [v] := Early.encode [x] | none
    pure (key,v)
  let actuals ← group t "args"
  guard (actuals.length == widths.length)
  let args ← (actuals.zip widths).mapM fun (x,n) => argument u x n
  let frame ← Rest.arrange t {original := head,defaults} ⟨← spelling u f,args.map Prod.snd⟩
  guard (frame.args.length == actuals.length)
  let occupied := frame.args.flatMap Written.positions
  let omitted ← (head.inputs.zipIdx.filter (fun x => !occupied.contains x.2)).mapM fun (param,i) => do
    return (i,← (Rest.defaults head fills).lookup param.binder)
  return ⟨site u t,nameSite u f,head,(args.map Prod.fst).zip (frame.args.map Written.positions),omitted,none,frame.bundle,[],false,[]⟩

def element (c : Direct) (b : Rest.Bundle) : Option Ground := do
  let p := (← c.head.inputs[b.slot]?).param
  guard p.variadic
  let .slice e := p.type | none
  return e

def inputs (c : Direct) : Option (List Wiring.Pack) :=
  c.written.mapM fun (_,slots) => slots.mapM fun i => do
    if let some b := c.bundle then
      if b.member c.head.inputs.length i then return (← c.element b,.value)
    return ((← c.head.inputs[i]?).param.type,.value)

end Direct
end Production.Standard.General.Source.Raw

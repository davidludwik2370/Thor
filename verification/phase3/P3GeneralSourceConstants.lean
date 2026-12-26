import P3GeneralSourceArms
import P3GeneralUntyped
import P3GeneralSourceOperators

/- Closed untyped expressions reuse the arithmetic rules. Elaborating
   an operand here cannot perform an effect or run a procedure. -/
namespace Production.Standard.General.Source.Raw
open PartC (Site)
open ThorFrontParse (Tree)
open Sequence.Fold Untyped
set_option autoImplicit false

def spelling (u : Frontend.Unit) (t : Tree) :=
  ThorFrontLex.decode (ThorIndexRoute.field u.file.raw t.span)

def numeral (u : Frontend.Unit) (t : Tree) : Option Scalar := do
  let cs := (← spelling u t).toList
  if let some i := Exact.whole cs then return .whole i
  guard (cs.any (fun c => c == '.' || c == 'E' || c == 'e'))
  let d ← Exact.decimal cs
  guard d.cycle.isEmpty
  return .decimal d.exact

def combine (op : String) (x y : Scalar) : Option Scalar := do
  match op,x,y with
  | "&&",.flag b,.flag c => return .flag (b && c)
  | "||",.flag b,.flag c => return .flag (b || c)
  | "/",.whole a,.whole b => return .whole (← Numbers.integer "/" a b)
  | "/",_,_ =>
    let q ← Numbers.rational "/" (← number x) (← number y)
    return dec q (negative x != negative y)
  | _,_,_ => binary (← Calls.infixOp op) x y

open Resolved.Core

namespace Types
def primitive (name : String) : Option Ground := do
  guard (["int","uint","uintptr","bool","b8","b16","b32","b64","f16","f32","f64",
    "string","cstring","rune","rawptr","typeid","any"].contains name ||
    (Resolved.Core.WordType.read name).isSome)
  return .native name

def scalarType : Untyped.Scalar → Ground
  | .whole _ => .native "int"
  | .decimal .. => .native "f64"
  | .flag _ => .native "bool"

def scalarAt (x : Untyped.Scalar) : Ground → Option Item
  | .native "int" => Untyped.convert .integer x
  | .native "bool" => Untyped.convert .boolean x
  | .native "f16" => Untyped.convert (.floating .half) x
  | .native "f32" => Untyped.convert (.floating .single) x
  | .native "f64" => Untyped.convert (.floating .double) x
  | .native name => do
    let q ← Untyped.number x
    match Numbers.Kind.read name with
    | some .rational => return .big (.fraction q)
    | some .integer =>
      guard (q.den == 1)
      return .big (.whole q.num)
    | none => pure ()
    let w ← WordType.read name
    guard (q.den == 1)
    Scalars.number (.word w) q.num false
  | _ => none

end Types

namespace Body
def reprOf : Ground → Option ScalarRep
  | .native "int" => some .integer
  | .native "bool" => some .flag
  | .native "f16" => some (.binary .half)
  | .native "f32" => some (.binary .single)
  | .native "f64" => some (.binary .double)
  | .native name => (WordType.read name).map ScalarRep.word
  | _ => none

def scalarAbi (t : Ground) : Option Abi :=
  (numberKind t).map Abi.big <|> (reprOf t).map ScalarRep.abi

end Body

-- Literal expressions are exact until contextual conversion. A typed
-- result keeps the declared representation through aliases and defaults.
inductive Constant where
  | literal (x : Scalar)
  | contextual (ordinary : Option Scalar) (ratio : Option Rat)
  | typed (ty : Ground) (item : Item)
  | text (bytes : ThorInput.Bytes)

namespace Constant

def type? : Constant → Option Ground
  | .literal _ | .text _ | .contextual .. => none
  | .typed ty _ => some ty

def defaultType : Constant → Ground
  | .literal x => Types.scalarType x
  | .text _ => .native "string"
  | .contextual a _ => (a.map Types.scalarType).getD (.native "int")
  | .typed ty _ => ty

def asType : Constant → Ground → Option Item
  | .literal x,t => Types.scalarAt x t
  | .text bytes,t => if t == .native "string" then some (.data (Calls.textChunk bytes)) else none
  | .contextual a r,t =>
    if numberKind t == some .rational then r.map fun q => .big (.fraction q)
    else a.bind fun x => Types.scalarAt x t
  | .typed ty v,t => if ty = t then some v else none

theorem fixed {ty v t x} (ok : asType (.typed ty v) t = some x) :
    ty = t ∧ v = x := by
  simp [asType] at ok
  exact ok

def flag? : Constant → Option Bool
  | .literal (.flag x) | .typed (.native "bool") (.data (.flag x)) => some x
  | _ => none

def integer? : Constant → Option Int
  | .literal (.whole x) | .contextual (some (.whole x)) _ => some x
  | .typed (.native "int") (.data (.number x)) => some x.toInt
  | _ => none

def restore (v : PartC.Value) : Option Constant := do
  let ty := Ground.native v.ty
  let x ← Early.restore (← Body.scalarAbi ty) v
  guard (Early.encode [x] = [v])
  return .typed ty x

theorem roundTrip {v x} (h : restore v = some x) :
    ∃ item, x = .typed (.native v.ty) item ∧ Early.encode [item] = [v] := by
  simp only [restore,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,ok,rfl⟩ := h
  exact ⟨_,rfl,by simpa [guard] using ok⟩

def apply (op : ScalarOp.OperationAt) (args : List Constant) : Option Constant := do
  return .typed op.output (← Compile.scalar op (args.map asType))

-- Division of two integer literals truncates in ordinary syntax but
-- stays exact under a rational destination. Carry both interpretations
-- only across untyped arithmetic. A named constant fixes its expression
-- in its own declaration, before the use site's context is known.
def freeze : Constant → Option Constant
  | .contextual a _ => a.map .literal
  | x => some x

theorem fixedContext (x y : Constant) (closed : freeze x = some y) :
    freeze y = some y := by
  cases x with
  | contextual a _ => cases a <;> simp [freeze] at closed <;> simp [← closed,freeze]
  | _ => simp [freeze] at closed; simp [← closed,freeze]

def ordinary : Constant → Option Scalar
  | .literal a => some a
  | .contextual a _ => a
  | _ => none

def ratio : Constant → Option Rat
  | .literal a => number a
  | .contextual _ r => r
  | _ => none

def alternatives (a : Option Scalar) (r : Option Rat) : Option Constant := do
  guard (a.isSome || r.isSome)
  if r == a.bind number then return .literal (← a)
  return .contextual a r

-- Native comparisons and logical negation yield an untyped Boolean
-- even when their operands are typed. An explicit bool conversion
-- and logical conjunction or disjunction do not apply this rule.
def predicateOp (op : String) :=
  ["!","==","!=","<","<=",">",">=","in","not_in"].contains op

def folded (op : String) (v : Constant) : Constant :=
  if predicateOp op then match v.flag? with
    | some b => .literal (.flag b)
    | none => v
  else v

def unaryAt (p : Site) (op : String) (x : Constant) : Option Constant := do
  match x with
  | .text _ => none
  | .literal a => return .literal (← unary op a)
  | .contextual a r =>
    guard (op == "-" || op == "+")
    alternatives (a.bind (unary op)) (r.map fun n => if op == "-" then -n else n)
  | .typed t _ => return folded op (← apply (← ScalarOp.unary p op t) [x])

def binaryAt (p : Site) (op : String) (x y : Constant) : Option Constant := do
  if let some t := x.type? <|> y.type? then
    let v ← apply (← ScalarOp.binary p op t) [x,y]
    if (numberKind t).isSome then return v
    return folded op v
  if let (.text _,.text _) := (x,y) then
    let r ← apply (← ScalarOp.binary p op (.native "string")) [x,y]
    return .literal (.flag (← r.flag?))
  let a := do combine op (← x.ordinary) (← y.ordinary)
  if ["+","-","*","/"].contains op then
    alternatives a (do Numbers.rational op (← x.ratio) (← y.ratio))
  else return .literal (← a)

-- A runtime choice checks both results even if its condition is
-- known. A static when expression checks only the retained syntax.
def select (c x y : Constant) : Option Constant := do
  let b ← c.flag?
  if let some ty := x.type? <|> y.type? then
    let a ← x.asType ty
    let d ← y.asType ty
    return .typed ty (if b then a else d)
  guard (x.defaultType = y.defaultType)
  return if b then x else y

end Constant

namespace Body.Switch

-- Preserve untyped constants until the comparison or the eventual
-- destination fixes their type. A dynamic selector is never a default.
def staticTest (u : Frontend.Unit) (read : Tree → Option Constant)
    (key : Option Constant) (t : Tree) : Option Bool := do
  let some x := key | (← read t).flag?
  let r := header t
  let atSite := Constant.binaryAt (site u t)
  if r.kind == "Binary" && ["..<","..="].contains r.op then
    let lo ← read (← child t "left")
    let hi ← read (← child t "right")
    let op := if r.op == "..=" then "<=" else "<"
    guard (← (← atSite op lo hi).flag?)
    let lower ← (← atSite "<=" lo x).flag?
    let upper ← (← atSite op x hi).flag?
    return lower && upper
  if r.kind == "CaseComparison" then
    guard (["!=","<","<=",">",">="].contains r.op)
    (← atSite r.op x (← read (← child t "expr"))).flag?
  else (← atSite "==" x (← read t)).flag?

def resolveArm (u : Frontend.Unit) (t : Tree) (read : Tree → Option Constant) : Option Tree := do
  let tree ← surface t "CompileSwitchExpr"
  let key ← tree.selector.mapM read
  let [other] := tree.rows.filter (·.tests.isEmpty) | none
  first (staticTest u read key) (some other.body) (tree.rows.map fun r => (r.tests,r.body))

end Body.Switch

-- A failed constant operation is not an invitation to retry it at
-- runtime. With a dynamic left operand still reject a known bad divisor,
-- shift count or power. Unknown values keep the ordinary runtime trap.
def evaluateNumeric (op : ScalarOp.OperationAt) (args : List (Option Constant)) :
    Option (Option Constant) := do
  if let some xs := args.mapM id then return some (← Constant.apply op xs)
  let slots := args.zip op.inputs
  let swapped := match op.action with | .construct _ s => s | _ => false
  if let [_,(some b,ty)] := (if swapped then slots.reverse else slots) then
    let v ← b.asType ty
    let q ← match v with
      | .big n => some n.asRat
      | _ => (Scalars.integralValue v).map (fun a => Rat.ofInt a.2)
    match op.action with
    | .construct .. => guard (q != 0)
    | .strict (.exactOp (.binary sym)) =>
      if ["/","%","%%"].contains sym then guard (q != 0)
      if ["<<",">>"].contains sym then guard (q ≥ 0 && (sym != "<<" || q.num < 2^63))
      if sym == "**" then guard (q.den == 1 && (numberKind ty == some .rational || q ≥ 0))
    | _ => pure ()
  return none

-- Explicit scalar conversion has one unlabeled operand. Assignment
-- does not grant the same conversions. In particular the conversion
-- to a narrow integer must distinguish a constant from a runtime read.
def castArgument (t : Tree) : Option Tree := do
  guard ((header t).kind == "Call" && ((header t).wire.roles.lookup "ellipsis").isNone)
  let [x] ← group t "args" | none
  guard ((header x).kind != "FieldValue")
  return x

def Constant.scalarValue : Constant → Option Scalar
  | .typed ty item => do
    let _ ← Body.reprOf ty
    match item with
    | .data (.flag b) => return .flag b
    | .floating f => return .decimal f.signed f.negative
    | _ => return .whole (← Scalars.integralValue item).2
  | v => v.ordinary

def Constant.convert (dst : Ground) (v : Constant) : Option Constant := do
  if dst == .native "string" then return .typed dst (← v.asType dst)
  let target ← Body.reprOf dst
  let x ← v.scalarValue
  let n := match x with
    | .flag b => if Scalars.integralType target then .whole (if b then 1 else 0) else x
    | _ => x
  return .typed dst (← Types.scalarAt n dst)

theorem convertedType {t x v} (ok : Constant.convert t x = some v) :
    v.type? = some t := by
  unfold Constant.convert at ok
  split at ok
  · simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    rfl
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
  rfl

-- The operand occurs once. The only extra operands are constants for
-- selecting 0/1 from a flag or comparing an integer with zero.
def conversion (p : Site) (src dst : Ground) : Option (ScalarOp.OperationAt × List Constant) := do
  let a ← Body.reprOf src
  let b ← Body.reprOf dst
  if src == dst then return (⟨p,.identity,[src],dst⟩,[])
  if a == .flag then
    guard (Scalars.integralType b)
    return (⟨p,.select,[src,dst,dst],dst⟩,[.literal (.whole 1),.literal (.whole 0)])
  if b == .flag then
    guard (Scalars.integralType a)
    return (← ScalarOp.binary p "!=" src,[.literal (.whole 0)])
  let op := match a,b with
    | _,.binary fmt => Operation.floatCast fmt
    | .binary _,.integer => .floatInteger
    | _,_ => .scalar (.integral b)
  return (⟨p,.strict op,[src],dst⟩,[])

def numericArguments (t : Tree) : Option (List Tree × Bool) := do
  guard (((header t).wire.roles.lookup "ellipsis").isNone)
  let args ← group t "args"
  let labels ← args.mapM fun x => do
    if (header x).kind != "FieldValue" then return ""
    let f ← child x "field"
    guard ((header f).kind == "Ident")
    return (header f).name
  match labels with
  | [""] | ["value"] | ["",""] | ["","denominator"] | ["numerator","denominator"] =>
    return (args,false)
  | ["denominator","numerator"] => return (args,true)
  | _ => none

def numericField (t : Tree) : Option String := do
  let f ← child t "field"
  guard ((header t).op == "." && (header f).kind == "Ident")
  return (header f).name

-- Require identical binding decisions before and after selection,
-- including the absence of a declaration shadowing a built-in.
def constantIn (bs : Frames) (s : Universe) (prior final : Catalog.Answers) (u : Frontend.Unit)
    (lookup : Site → Option Constant) (t : Tree) (xs : Parts (Option Constant)) :
    Option Constant := do
  if let some v := s.computed.lookup (site u t) then return ← Constant.restore v.value
  match (header t).kind with
  | "Literal" =>
    if let some text := Constants.literal (← spelling u t) then
      return .text text.bytes
    return .literal (← numeral u t)
  | "WhenExpr" =>
    let b ← (← role t xs "cond").flag?
    role t xs (if b then "x" else "y")
  | "Ternary" => Constant.select (← role t xs "cond") (← role t xs "x") (← role t xs "y")
  | "Call" =>
    let f ← child t "callee"
    let .inl name ← binding s prior u f bs | none
    guard (binding s final u f bs == some (.inl name))
    if let some ty := Types.primitive name then
      let arg ← castArgument t
      return ← Constant.convert ty (← (← part xs arg.span))
    guard (ThorFrontParse.thorMode u.file.name false)
    let k ← Numbers.Kind.read name
    let (_,swap) ← numericArguments t
    let args ← named t xs "args"
    Constant.apply (← ScalarOp.construct (site u t) k (args.map Constant.type?) swap) args
  | "Ident" | "Selector" =>
    if let some x := role t xs "expr" then
      if x.type? == some (numericType .rational) then
        return ← Constant.apply (← ScalarOp.part (site u t) (← numericField t)) [x]
    let name ← binding s prior u t bs
    guard (binding s final u t bs == some name)
    match name with
    | .inl "true" => return .literal (.flag true)
    | .inl "false" => return .literal (.flag false)
    | .inr d => lookup d.site
    | _ => none
  | "FieldValue" => role t xs "value"
  | "Paren" => role t xs "expr"
  | "Unary" => Constant.unaryAt (site u t) (header t).op (← role t xs "expr")
  | "Binary" => Constant.binaryAt (site u t) (header t).op (← role t xs "left") (← role t xs "right")
  | _ => none

-- Use the same selection for declarations, dimensions, checks and
-- runtime operands. One scalar context cannot absorb a result list.
def scalarIn (bs : Frames) (s : Universe) (a b : Catalog.Answers) (u : Frontend.Unit)
    (lookup : Site → Option Constant) :=
  Body.Switch.visit (constantIn bs s a b u lookup) fun t read => do
    let selected ← Body.Switch.resolveArm u t read
    let [only] ← Body.Switch.results selected | none
    read only

def constant := scalarIn []

def constants (s : Universe) (a b : Catalog.Answers) :=
  expand s a (fun earlier d => do
    guard (((header d.binder.declaration).wire.roles.lookup "type").isNone)
    (constant s a b d.unit earlier d.value).bind Constant.freeze) (declarations s)

def closedScalar (s : Universe) (a b : Catalog.Answers) (u : Frontend.Unit) :=
  constant s a b u (constants s a b)

def dimension (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree) :
    Option Nat := do
  let n ← (← closedScalar s a a u t).integer?
  guard (0 ≤ n)
  return n.toNat

theorem integral {s a u t n} (ok : dimension s a u t = some n) :
    (closedScalar s a a u t).bind Constant.integer? = some n := by
  simp only [dimension,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨v,hit,i,num,_,nonneg,rfl⟩ := ok
  simp [hit,num,Int.toNat_of_nonneg (show 0 ≤ i by simpa [guard] using nonneg)]

end Production.Standard.General.Source.Raw

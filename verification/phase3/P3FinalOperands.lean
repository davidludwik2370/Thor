import P3FinalWritten

namespace Production.Standard.Final.Written
open PartC (Site Callee Value)
open General General.Source General.Spec Source.Sequence.Fold Scopes
open ThorFrontParse (Tree)
open General.Spec.Calculus
set_option autoImplicit false

-- These additional positions come only from an enclosing syntax
-- rule. A continuation never obtains a separate copy of the statement.
inductive Focus where
  | term (t : Tree)
  | initialized (t : Tree)
  | rest (block : Tree) (pending : List Tree)
  | absent (owner : Tree)

def Focus.anchor : Focus → Tree
  | .term t | .initialized t | .absent t | .rest t [] => t
  | .rest _ (x::_) => x

def terms := List.map Focus.term

-- The compile-time test belongs to the static agenda, even in a
-- procedure body. A same-named ordinary call remains executable.
def assertion (u : Frontend.Unit) (t : Tree) : Option (Site × Tree) := do
  guard (kind t == "Call" && !has t "ellipsis")
  let f ← Raw.child t "callee"
  guard (kind f == "Directive" && (Raw.header f).name == "assert")
  let cond::rest ← Raw.group t "args" | none
  match rest with
  | [] => pure ()
  | [msg] => guard (Raw.Static.message u msg).isSome
  | _ => none
  return (Raw.site u f,cond)

def staticStatement (u : Frontend.Unit) (t : Tree) :=
  kind t == "ExpressionStatement" && ((Raw.child t "expr").bind (assertion u)).isSome

def statements (u : Frontend.Unit) (sub : Raw.Substitution) (a : Catalog.Answers)
    (t : Tree) : Option (List Tree) := do
  let b ← Raw.block u sub t
  guard (b.order.all fun x => (Catalog.active a x.path).isSome)
  return (Catalog.present a b.order).filter fun x =>
    !(kind x == "When" || Raw.staticSwitch x || staticStatement u x ||
      (kind x == "Declaration" && !Raw.variableGroup x))

def whenChild (u : Frontend.Unit) (sub : Raw.Substitution) (a : Catalog.Answers)
    (t : Tree) : Option (Catalog.Path × Tree) := do
  if let some sw := Raw.Body.Switch.surface t "CompileSwitchExpr" then
    let chosen ← sw.rows.mapM fun arm => do
      let key := (Raw.site u arm.body,sub)
      return (← a key,key,arm.body)
    let [(_,key,body)] := chosen.filter Prod.fst | none
    return ([([key],true)],body)
  guard (kind t == "WhenExpr")
  let key := (Raw.site u (← Raw.child t "cond"),sub)
  let b ← a key
  return ([([key],b)],← Raw.child t (if b then "x" else "y"))

def splitArgs (t : Tree) (how : Contexts.Failure) : Option (List Tree) := do
  match how with
  | .propagate => guard (kind t == "OrReturn"); role t ["expr"]
  | .panic => guard (kind t == "OrPanic"); role t ["expr"]
  | .expression =>
    guard (kind t == "OrElse" && !feature (← Raw.child t "y") "FallbackList")
    role t ["x","y"]
  | .values keep =>
    guard (kind t == "OrElse")
    let y ← Raw.child t "y"
    guard (feature y "FallbackList")
    let all ← Raw.group y "args"
    guard (all.map (fun x => !ident x "_") == keep)
    return (← Raw.child t "x") :: all.filter fun x => !ident x "_"

def pieces (u : Frontend.Unit) (t : Tree) : Option (Bool × List Raw.Slot.Print.Piece) := do
  guard (feature t "Interpolation")
  let (manual,chunks) ← Interpolation.parse (.mk (← Raw.spelling u t) (Raw.site u t) [])
  let ps ← chunks.mapM Raw.Slot.Print.readPiece
  let actual := (← args t).map (Raw.site u)
  guard ((ps.flatMap Raw.Slot.Print.ports).map Prod.fst == actual)
  return (manual,ps)

def piece : Raw.Slot.Print.Piece → Piece Unit → Prop
  | .literal bs,.bytes data => bs = data.map UInt8.toNat
  | .field _ fmt width,.field other _ _ w => fmt = other ∧ width.isSome = w.isSome
  | _,_ => False

def interpolation (u : Frontend.Unit) (t : Tree) (manual : Bool) (ps : List (Piece Unit)) :=
  ∃ originals, pieces u t = some (manual,originals) ∧ originals.length = ps.length ∧
    ∀ pair ∈ originals.zip ps, piece pair.1 pair.2

def compare : String → Option Choice.Relation
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | "==" => some .eq | "!=" => some .ne | _ => none

def testsOf (t : Tree) (label : Label Unit) : Option (List Tree) := do
  match label with
  | .condition _ => return [t]
  | .exact _ => return []
  | .range closed .. =>
    guard (kind t == "Binary" && op t == (if closed then "..=" else "..<"))
    return []
  | .compare rel _ =>
    guard (kind t == "CaseComparison" && compare (op t) == some rel)
    role t ["expr"]
  | .bounds closed .. =>
    guard (kind t == "Binary" && op t == (if closed then "..=" else "..<"))
    role t ["left","right"]

def testValue (known : Site → Option Value) (u : Frontend.Unit) (t : Tree) :
    Label Unit → Prop
  | .exact x => kind t ≠ "CaseComparison" ∧ known (Raw.site u t) = some x
  | .range _ lo hi => ((Raw.child t "left").bind fun x => known (Raw.site u x)) = some lo ∧
      ((Raw.child t "right").bind fun x => known (Raw.site u x)) = some hi
  | _ => True

-- Restore the selector and arms in *source* order. The parser stores
-- switch-expression results ahead of the subject and tests.
def arms (t : Tree) : Option Raw.Body.Switch.Syntax := do
  if kind t == "Switch" then
    let b ← Raw.child t "body"
    let rows ← (Raw.children b).mapM fun arm => do
      guard (kind arm == "Case")
      return Raw.Body.Switch.Arm.mk (← Raw.group arm "types") arm
    return ⟨Raw.child t "expr",rows⟩
  Raw.Body.Switch.surface t "SwitchExpr"

def armParts (u : Frontend.Unit) (sub : Raw.Substitution) (a : Catalog.Answers)
    (r : Row Unit) (arm : Raw.Body.Switch.Arm) : Option (List Focus) := do
  guard (r.labels.length == arm.tests.length)
  let labels ← (arm.tests.zip r.labels).mapM fun z => testsOf z.1 z.2
  let t := arm.body
  let body ← match r.ending with
    | .statement => do
      guard (kind t == "Case")
      pure [Focus.rest t (← statements u sub a t)]
    | .keep => do
      guard (feature t "SwitchBreak")
      pure []
    | .stops => do
      guard (kind t != "Case" && !feature t "SwitchBreak")
      pure [Focus.term t]
    | .yields => do
      guard (kind t != "Case")
      pure (terms (← Raw.Body.Switch.results t))
  guard (r.body.length == body.length)
  return terms labels.flatten ++ body

def switchParts (v : Place) (a : Catalog.Answers) (known : Site → Option Value)
    (subject : Option Ground) (partialEnum : Bool) (rs : List (Row Unit)) (parts : List Focus) :=
  ∃ shape piecesAt, arms v.node = some shape ∧ shape.selector.isSome = subject.isSome ∧
    partialEnum = ((Raw.details v.node).attributes.contains ("partial","true")) ∧
    shape.rows.length = rs.length ∧
    (shape.rows.zip rs).mapM (fun z => armParts v.unit v.sub a z.2 z.1) = some piecesAt ∧
    (∀ z ∈ shape.rows.zip rs, ∀ pair ∈ z.1.tests.zip z.2.labels,
      testValue known v.unit pair.1 pair.2 ∧
      (match pair.2 with | .condition _ => subject = none | _ => subject ≠ none)) ∧
    parts = terms shape.selector.toList ++ piecesAt.flatten

def callText (v : Place) (call : Phases.Call) :=
  call.atUse = v.key ∧ invoked v.unit v.node call.selection.group.syntaxAtCall ∧
    Raw.Rest.spread v.node = some call.selection.group.spread

def collection (v : Place) (form : CollectionForm) (xs : List Tree) : Prop :=
  let t := v.node
  match form with
  | .index sub => subscript t = some (sub,xs)
  | .set _ act => setOp t act ∧ operands t = some xs
  | .each l bs => kind t = "Range" ∧ role t ["expr","body"] = some xs ∧
    l.label = v.key ∧
    (Raw.rangeNames v.unit t).map (List.map (fun b => (b.site,b.name))) =
      some (bs.map fun b => (b.site,b.name))
  | .gather _ bs spread guarded =>
    ∃ f, Raw.Collection.read t = some f ∧ f.spread = spread ∧ f.test.isSome = guarded ∧
      (Raw.rangeNames v.unit f.loop).map (List.map (fun b => (b.site,b.name))) =
        some (bs.map fun b => (b.site,b.name)) ∧
      xs = [f.source] ++ f.test.toList ++ f.key.toList ++ [f.value]

def expression (v : Place) (form : Expression) (xs : List Tree) : Prop :=
  let t := v.node
  match form with
  | .binary sym => kind t = "Binary" ∧ op t = sym ∧ role t ["left","right"] = some xs
  | .complement => kind t = "Unary" ∧ op t = "~" ∧ role t ["expr"] = some xs
  | .interval closed neg => interval t closed neg = some xs
  | .array => kind t = "Compound" ∧ leading v.unit t = some "[" ∧ Raw.group t "elems" = some xs
  | .member neg n => contains t neg ∧ role t ["left","right"] = some xs ∧
      ∀ len, n = some len → ∃ y es, Raw.child t "right" = some y ∧
        Raw.group y "elems" = some es ∧ es.length = len
  | .extreme high spread =>
    (Raw.child t "callee").any (fun x => ident x (if high then "max" else "min")) ∧
    args t = some xs ∧ spread.length = xs.length ∧
    spread = xs.zipIdx.map fun (x,j) =>
      let lo := if j = 0 then t.span.1 else (xs[j-1]?.map (·.span.2)).getD x.span.1
      (ThorFrontParse.join v.unit.pieces).any fun tk =>
        lo ≤ tk.pos && ThorFrontParse.finish tk ≤ x.span.1 && ThorFrontParse.txt tk == ".."

end Production.Standard.Final.Written

import P3FinalScopes

/- Original syntax constraints for the compositional clauses. These are
   equations on one node and its immediate operands. They neither execute
   a procedure nor depend on its eventual result. -/
namespace Production.Standard.Final.Written
open PartC (Callee Site Value)
open General General.Source General.Spec Source.Sequence.Fold Scopes
open ThorFrontParse (Tree)
set_option autoImplicit false

def role (t : Tree) (keys : List String) := keys.mapM (Raw.child t)
def has (t : Tree) (key : String) := ((Raw.header t).wire.roles.lookup key).isSome

-- Optional child versus missing child for a present role.
def optional (t : Tree) (key : String) : Option (List Tree) :=
  if has t key then role t [key] else some []

def kind (t : Tree) := (Raw.header t).kind
def op (t : Tree) := (Raw.header t).op
def ident (t : Tree) (name : String) := kind t == "Ident" && (Raw.header t).name == name
def feature (t : Tree) (tag : String) := (Raw.Body.Switch.feature tag t).isSome

def operand (x : Tree) : Option Tree :=
  if kind x == "FieldValue" then Raw.child x "value" else some x

def args (t : Tree) : Option (List Tree) := do
  guard (kind t == "Call")
  (← Raw.group t "args").mapM operand

def invoked (u : Frontend.Unit) (t : Tree) (call : Invocation) : Prop :=
  kind t = "Call" ∧
  (Raw.child t "callee").bind (Raw.spelling u) = some call.callee ∧
  ∃ xs, Raw.group t "args" = some xs ∧ xs.length = call.args.length ∧
    ∀ z ∈ xs.zip call.args, ∃ p a,
      Raw.Direct.argument u z.1 z.2.values.length = some (p,a) ∧
      a.label = z.2.label ∧ a.spelling = z.2.spelling

def leading (u : Frontend.Unit) (t : Tree) :=
  (u.pieces.find? (·.pos == t.span.1)).map ThorFrontParse.txt

def tail (u : Frontend.Unit) (t : Tree) :=
  if leading u t == some "return" then
    if (Raw.group t "values").any List.isEmpty then End.bare else End.explicit
  else End.expression

-- Only exact lexical atoms are supplied by the inherited language. Do
-- not ask for the value of an arbitrary expression as a "literal".
def literal (other : String → String → Option Spec.Literal) (u : Frontend.Unit)
    (t : Tree) : Option Spec.Literal := do
  if ident t "nil" then return .nil
  if ident t "true" || ident t "false" then return .scalar (.flag (ident t "true"))
  guard (kind t == "Literal")
  if let some x := Raw.numeral u t then return .scalar x
  let text ← Raw.spelling u t
  if let some str := Production.Literal.unquote text then return .text str.toUTF8.data.toList
  other (op t) text

def typeAt (s : Raw.Universe) (a : Catalog.Answers) (v : Place) (t : Tree) :=
  (Raw.Types.readScoped s a v.unit v.frames (Raw.Types.definitions s a)
    (Raw.constants s a a) t).bind Raw.Types.Part.ground

-- As for Raw.Body.markers, each edit belongs to the preceding binder,
-- never every member of a multi-name declaration.
def owners (u : Frontend.Unit) (t : Tree) (ns : List Names.Entry) : Option (List Site) := do
  let mut result := []
  for (lo,hi,replacement) in (Raw.details t).edits do
    if replacement == "=" then continue
    guard (replacement == "" && ThorFrontLex.decode (ThorIndexRoute.field u.file.raw (lo,hi)) == some "~")
    let n ← (ns.takeWhile fun n => n.site.2.2 ≤ lo).getLast?
    guard (n.name != "_" && !result.contains n.site)
    result := n.site :: result
  return result

def binders (v : Place) (annotation : Option Ground) : Option (List Binder) := do
  let t := v.node
  guard (kind t == "Declaration" && Raw.variableGroup t)
  guard (has t "type" == annotation.isSome)
  let names ← Raw.localNames v.unit t
  let clean ← owners v.unit t names
  let fixed := (Raw.details t).edits.any (·.2.2 == "=")
  return names.map fun n => ⟨n.site,n.name,annotation,fixed,clean.contains n.site⟩

def ascribed (s : Raw.Universe) (a : Catalog.Answers) (v : Place) :=
  (Raw.child v.node "type").bind (typeAt s a v)

def subscript (t : Tree) : Option (Calls.Subscript × List Tree) := do
  match kind t with
  | "Index" => return (.item,← role t ["expr","index"])
  | "Slice" =>
    let lo ← optional t "low"
    let hi ← optional t "high"
    return (.range (!lo.isEmpty) (!hi.isEmpty),(← Raw.child t "expr") :: (lo ++ hi))
  | _ => none

def operands (t : Tree) : Option (List Tree) := do
  match kind t with
  | "Binary" => role t ["left","right"]
  | "Assignment" => return (← Raw.group t "lhs") ++ (← Raw.group t "rhs")
  | "Unary" | "Paren" | "Deref" | "TypeAssertion" | "Cast" => role t ["expr"]
  | "Compound" => (← Raw.group t "elems").mapM operand
  | "Call" => args t
  | _ => none

def contains (t : Tree) (neg : Bool) :=
  kind t == "Binary" && op t == (if neg then "not_in" else "in")

def interval (t : Tree) (closed neg : Bool) : Option (List Tree) := do
  guard (contains t neg)
  let rhs ← Raw.child t "right"
  guard (kind rhs == "Binary" && op rhs == (if closed then "..=" else "..<"))
  return (← Raw.child t "left") :: (← role rhs ["left","right"])

def setOp (t : Tree) : Raw.Sets.Action → Bool
  | .literal => kind t == "Compound" && has t "type"
  | .contains neg => contains t neg
  | .equals neg => kind t == "Binary" && op t == (if neg then "!=" else "==")
  | .change remove => kind t == "Assignment" && op t == (if remove then "-=" else "+=")
  | .combine how inplace =>
    if inplace then kind t == "Assignment" && (op t).endsWith "=" &&
      Raw.Sets.algebra ((op t).dropEnd 1).toString == some how
    else kind t == "Binary" && Raw.Sets.algebra (op t) == some how

-- Native strict operators are addressed by their own identity. No
-- arbitrary descendant, block, lazy operation or Thor token can occupy
-- an Odin leaf. A native intrinsic call also needs predeclared lookup.
def strictOp (t : Tree) : Option String := do
  match kind t with
  | "Unary" =>
    guard (["+","-","!","~","&","^"].contains (op t))
    return "unary:" ++ op t
  | "Binary" =>
    guard (["+","-","*","/","%","%%","&","|","~","&~","<<",">>","==","!=",
      "<","<=",">",">=","in","not_in","..<","..="].contains (op t))
    return "binary:" ++ op t
  | "Deref" => return "deref"
  | "Selector" =>
    let f ← Raw.child t "field"
    guard (kind f == "Ident")
    return "field:" ++ (Raw.header f).name
  | _ => none

def native (s : Raw.Universe) (a : Catalog.Answers) (v : Place) : Option (String × List Tree) := do
  let t := v.node
  if kind t == "Call" then
    let f ← Raw.child t "callee"
    let .inl name ← Raw.binding s a v.unit f v.frames | none
    guard (f.span.1 < f.span.2 && !name.startsWith "__thor_")
    return ("builtin:" ++ name,← args t)
  let name ← strictOp t
  if kind t == "Selector" then return (name,← role t ["expr"])
  return (name,← operands t)

end Production.Standard.Final.Written

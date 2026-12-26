import P3FinalOperands

/- Relate a typed tree to the original, irrespective of evaluation order.
   Declaration initializers, defers and sequenced statements are the only
   places where the rest of the block becomes a child. In particular no
   list of independently valid spans is a substitute for this relation. -/
namespace Production.Standard.Final.Written
open PartC (Site Callee Value)
open General General.Source General.Spec Source.Sequence.Fold Scopes
open ThorFrontParse (Tree)
open General.Spec.Calculus
set_option autoImplicit false

def missingChild (t : Tree) (k : String) :=
  ((Raw.child t k).map Focus.term).getD (.absent t)

def jumpTarget (v : Place) (again : Bool) :=
  (v.parents.find? fun t => ["Range","For"].contains (kind t) ||
    (!again && kind t == "Switch")).map (Raw.site v.unit)

-- Only administrative wrappers are transparent. A stage marker is
-- checked on the enclosed call through its actual parent chain.
inductive Unwrap : Tree → Tree → Prop where
  | same (t) : Unwrap t t
  | statement {t x y} :
      kind t = "ExpressionStatement" → Raw.child t "expr" = some x →
      Unwrap x y → Unwrap t y
  | marker {t x y} :
      (feature t "Run" ∨ feature t "Runtime") → args t = some [x] →
      Unwrap x y → Unwrap t y

abbrev LexicalAtom := String → String → Option Spec.Literal

def structural (atom : LexicalAtom) (s : Raw.Universe) (a : Catalog.Answers)
    (v : Place) (rest : List Focus) : Structural → Prop :=
  let t := v.node
  let only := fun ks => ∃ ts, role t ks = some ts ∧ rest = terms ts
  fun form => match form with
  | .literal l => literal atom v.unit t = some l ∧ rest = []
  | .typeOf ty => typeAt s a v t = some ty ∧ rest = []
  | .discard _ => ident t "_" ∧ rest = []
  | .name n => ident t n ∧ n ≠ "_" ∧ rest = []
  | .parens => kind t = "Paren" ∧ only ["expr"]
  | .block => kind t = "Block" ∧ ∃ ts, statements v.unit v.sub a t = some ts ∧
      rest = [.rest t ts]
  | .assign count => kind t = "Assignment" ∧ op t = "=" ∧
      ∃ lhs rhs, Raw.group t "lhs" = some lhs ∧ Raw.group t "rhs" = some rhs ∧
        count = lhs.length ∧ rest = terms (lhs ++ rhs)
  | .test => kind t = "If" ∧ ∃ cond body, role t ["cond","body"] = some [cond,body] ∧
      rest = [.term cond,.term body,missingChild t "else"]
  | .ternary _ => kind t = "Ternary" ∧ only ["cond","x","y"]
  | .logic both => kind t = "Binary" ∧ op t = (if both then "&&" else "||") ∧
      only ["left","right"]
  | .loop => kind t = "For" ∧ ∃ cond body, role t ["cond","body"] = some [cond,body] ∧
      rest = [.term cond,.term body,missingChild t "post"]
  | .forever => kind t = "For" ∧ !has t "cond" ∧ !has t "post" ∧ only ["body"]
  | .jump again label => kind t = "Other" ∧ op t = (if again then "continue" else "break") ∧
      jumpTarget v again = some label ∧ rest = []
  | .exit how => kind t = "Return" ∧ how = tail v.unit t ∧
      ∃ vs, Raw.group t "values" = some vs ∧ rest = terms vs
  | .panic message =>
      ∃ f x, Raw.child t "callee" = some f ∧ Raw.binding s a v.unit f v.frames = some (.inl "panic") ∧
        args t = some [x] ∧ kind x = "Literal" ∧
        (Raw.spelling v.unit x).bind Production.Literal.unquote = some message ∧ rest = []
  | .empty | .thenDo | .bind .. | .delay => False

def queryOperand (s : Raw.Universe) (a : Catalog.Answers) (v : Place) : Option Place := do
  let f ← Raw.child v.node "callee"
  let .inr e ← Raw.binding s a v.unit f v.frames | none
  guard (Raw.Types.intrinsic s e)
  return v.down (← Raw.Types.queryCall v.node) v.frames

def application (s : Raw.Universe) (v : Place) (n : NamesAt) (o : Occurrence)
    (xs : List Tree) : ApplicationForm → Prop
  | .call c => callText v c ∧ atCursor callee n v o ∧ args v.node = some xs
  | .query c => ∃ w, queryOperand s n.answers v = some w ∧ c.atUse = v.key ∧
      invoked v.unit w.node c.selection.group.syntaxAtCall ∧
      Raw.Rest.spread w.node = some c.selection.group.spread ∧
      callee w = some (n.cursor o) ∧ args w.node = some xs
  | .callback _ src => invoked v.unit v.node src ∧
      ∃ f ys, Raw.child v.node "callee" = some f ∧ args v.node = some ys ∧ xs = f::ys
  | .reference _ => atCursor use n v o ∧ xs = []

def updateParts (t : Tree) : Option (String × Tree × Tree) := do
  guard (kind t == "Assignment")
  let [lhs] ← Raw.group t "lhs" | none
  let [rhs] ← Raw.group t "rhs" | none
  return (← Update.operator (op t),lhs,rhs)

def surface (s : Raw.Universe) (m : Project) (v : Place) (o : Occurrence)
    (xs : List Tree) : Surface → Prop
  | .update sym => ∃ x y, updateParts v.node = some (sym,x,y) ∧ xs = [x,y]
  | .odin name => native s m.basis.names.answers v = some (name,xs)
  | .location =>
      (kind v.node = "Directive" ∧ (Raw.header v.node).name = "location" ∨
        ∃ f, Raw.child v.node "callee" = some f ∧ kind f = "Directive" ∧
          (Raw.header f).name = "location" ∧ args v.node = some []) ∧ xs = []
  | .usingField name => ident v.node name ∧ xs = [] ∧
      ∃ ty key, usingAt s m v o name ty key
  | .service _ c => callText v c ∧ atCursor callee m.basis.names v o ∧ args v.node = some xs
  | .sorted _ src => invoked v.unit v.node src ∧ atCursor callee m.basis.names v o ∧ args v.node = some xs
  | .text manual ps => interpolation v.unit v.node manual ps ∧ args v.node = some xs

def callForm : Form → Option Phases.Call
  | .application (.call c) | .application (.query c) | .surface (.service _ c) => some c
  | _ => none

def node (atom : LexicalAtom) (s : Raw.Universe) (m : Project) (v : Place) (o : Occurrence)
    (parts : List Focus) : Form → Prop :=
  let a := m.basis.names.answers
  let known := fun k => (m.basis.constants (k,v.sub)).map Prod.snd
  let via := fun (ts : Option (List Tree)) => ts.map terms = some parts
  fun form => match form with
  | .structural op => structural atom s a v parts op
  | .branch (.switchOn subject partialEnum rows) => switchParts v a known subject partialEnum rows parts
  | .branch .fall => kind v.node = "Other" ∧ op v.node = "fallthrough" ∧ parts = []
  | .branch (.unwrap how) => via (splitArgs v.node how)
  | .expression expr => ∃ ts, expression v expr ts ∧ parts = terms ts
  | .collection c => ∃ ts, collection v c ts ∧ parts = terms ts
  | .application c => ∃ ts, application s v m.basis.names o ts c ∧ parts = terms ts
  | .surface op => ∃ ts, surface s m v o ts op ∧ parts = terms ts
  | .selected path => ∃ x, whenChild v.unit v.sub a v.node = some (path,x) ∧ parts = [.term x]

def initializer (t : Tree) : Option Tree := do
  guard (["For","If","Switch"].contains (kind t))
  Raw.child t "init"

-- The initializer and control share one synthetic block. The final
-- focus discharges the initializer exactly once before the control.
def remainder (block : Tree) (more : List Tree) : Focus :=
  match more with
  | [t] => if t.span == block.span && (initializer t).isSome then .initialized t
      else .rest block more
  | _ => .rest block more

def continuation (s : Raw.Universe) (a : Catalog.Answers) (v : Place)
    (block : Tree) (more : List Tree) (parts : List Focus) (form : Form) : Prop :=
  let t := v.node
  let next := remainder block more
  match form with
  | .structural (.bind bs) =>
    binders v (ascribed s a v) = some bs ∧
    ∃ xs, Raw.group t "values" = some xs ∧ parts = terms xs ++ [next]
  | .structural .delay => kind t = "Defer" ∧
    ∃ x, Raw.child t "stmt" = some x ∧ parts = [.term x,next]
  | .structural .thenDo => kind t ≠ "Declaration" ∧ kind t ≠ "Defer" ∧
    more ≠ [] ∧ parts = [.term t,next]
  | _ => False

-- A final ordinary statement inherits the tail position directly.
-- A declaration or defer still consumes the (possibly empty) suffix.
def atTerm (atom : LexicalAtom) (s : Raw.Universe) (m : Project)
    (v : Place) (tag : Forms.Tag Form) (parts : List Focus) (t : Tree) :=
  Unwrap t v.node ∧
  match initializer v.node with
  | some init => tag.syntaxData = .structural .block ∧ parts = [.rest v.node [init,v.node]]
  | none => node atom s m v tag.atUse parts tag.syntaxData

def atFocus (atom : LexicalAtom) (s : Raw.Universe) (m : Project)
    (v : Place) (tag : Forms.Tag Form) (parts : List Focus) : Focus → Prop
  | .initialized t => v.node = t ∧ node atom s m v tag.atUse parts tag.syntaxData
  | .term t => atTerm atom s m v tag parts t
  | .absent t | .rest t [] => v.node = t ∧ tag.syntaxData = .structural .empty ∧ parts = []
  | .rest block (t::more) =>
    (v.node = t ∧ continuation s m.basis.names.answers v block more parts tag.syntaxData) ∨
    (more = [] ∧ kind t ≠ "Declaration" ∧ kind t ≠ "Defer" ∧ atTerm atom s m v tag parts t)

-- Recursion is structural in the proposed typed syntax. Every edge has
-- a unique ordinal, even when two implicit operations share a span.
abbrev Boundary := Place → Forms.Tag Form → Contexts.Port → List Calculus.Syntax → Prop

def samePositions (checks : List (Focus → Prop)) (parts : List Focus) :=
  checks.length = parts.length ∧ ∀ z ∈ checks.zip parts, z.1 z.2

def aligned (atom : LexicalAtom) (s : Raw.Universe) (m : Project) (check : Boundary)
    (u : Frontend.Unit) (instances : List Callee) : Calculus.Syntax → Focus → Prop
  | .node tag port _ children, fromSource =>
    ∃ v parts, atSource s m v ∧ v.unit = u ∧ v.key = tag.atUse.atSource ∧
      v.owners = instances ∧ atFocus atom s m v tag parts fromSource ∧
      check v tag port children ∧
      samePositions (children.map (aligned atom s m check u instances)) parts

def tree (atom : LexicalAtom) (s : Raw.Universe) (m : Project) (check : Boundary)
    (v : Place) (instances : List Callee) (t : Calculus.Syntax) :=
  Forms.Placed (m.basis.sites instances) [] t ∧
  aligned atom s m check v.unit v.owners t (.term v.node)

def bodies (atom : LexicalAtom) (s : Raw.Universe) (m : Project) (check : Boundary) :=
  ∀ d ∈ m.program.source, ∃ v t body,
    atSource s m v ∧ v.enters d ∧ Raw.child v.node "body" = some t ∧
    v.inside d t = some body ∧ tree atom s m check body (d.key::d.enclosing) d.tree

end Production.Standard.Final.Written

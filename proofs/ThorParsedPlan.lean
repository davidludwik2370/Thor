import ThorParsedBodies

/- B2. The packet's child order is a serialization order. In particular
   the guard of a ternary comes second and an arrow call has an extra
   selector. A postponed operation retains the exact operand ids. -/
namespace ThorParsedPlan
open ThorOccurrenceProject
open ThorParsedTree
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

inductive Phase where
  | file | declarations | types | control | invoke | stage | optional
  | aggregate | helpers | metadata | opaque | inactive | pending | malformed
  deriving DecidableEq, Repr

-- A partition of the packet alphabet, checked below against the parser.
-- Assignment-shaped type-switch binders are dispatched by their enclosing control.
def boundaries : List (Phase × List String) := [
  (.file,["File","Package","Import","ForeignImport","ForeignBlock","Using"]),
  (.declarations,["Declaration","Field","Fields","PolyType","Procedure","ProcedureGroup"]),
  (.types,["ProcedureType","StructType","UnionType","EnumType","BitSetType","BitFieldType",
    "TypeidType","HelperType","DistinctType","MapType","MultiPointerType","PointerType",
    "ArrayType","DynamicArrayType","MatrixType","SetType"]),
  (.control,["Block","Defer","Branch","Return","Assignment","For","Range","If","TypeSwitch",
    "Switch","Case","SwitchExpr","CaseComparison","SwitchResults","SwitchBreak"]),
  (.invoke,["Call","SelectorCall"]),
  (.stage,["When","WhenExpr","CompileSwitch","CompileSwitchExpr","Run","Runtime"]),
  (.optional,["OrElse","OrReturn","OrPanic","OrBranch","FallbackList"]),
  (.aggregate,["Compound","FieldValue"]),
  (.helpers,["Interpolation","Comprehension","ComprehensionBody"]),
  (.metadata,["Attribute","Comment","Directive","Ellipsis"]),
  (.opaque,["Other","Unsafe"])]

def eager := ["Ident","Implicit","ImplicitSelector","Literal","Unary","Binary","Paren",
   "Selector","Deref","Index","MatrixIndex","Slice","Cast","AutoCast","TypeAssertion",
   "ExpressionStatement","Ternary"]

def alphabet := eager ++ boundaries.flatMap Prod.snd

theorem exhaustive : alphabet.Nodup ∧ (∀ s ∈ ThorFrontSyntax.grammar, s ∈ alphabet) ∧
    (∀ s ∈ alphabet, s ∈ ThorFrontSyntax.grammar) := by decide +kernel

def boundary (n : Node) :=
  if n.trivia then Phase.metadata
  else if n.row.kind == "Other" && ["break","continue","fallthrough"].contains n.row.op then .control
  else ((boundaries.find? (fun x => x.2.contains n.row.kind)).map Prod.fst).getD .malformed

-- The before/after lists are type or name operands. They participate in
-- binding and type checking, never in runtime argument evaluation.
inductive Recipe (α : Type) where
  | strict (before inputs after : List α)
  | replace (before : List α) (value : α)
  | gate (skip : Bool) (guard rhs : α)
  | choose (guard yes no : α)
  | deferTo (phase : Phase) (args : List α)
  deriving DecidableEq, Repr

variable {α β : Type}

def original : Recipe α → List α
  | .strict pre xs post => pre ++ xs ++ post
  | .replace pre x => pre ++ [x]
  | .gate _ l r => [l,r]
  | .choose g l r => [l,g,r]
  | .deferTo _ xs => xs

def map (f : α → β) : Recipe α → Recipe β
  | .strict pre xs post => .strict (pre.map f) (xs.map f) (post.map f)
  | .replace pre x => .replace (pre.map f) (f x)
  | .gate b l r => .gate b (f l) (f r)
  | .choose g l r => .choose (f g) (f l) (f r)
  | .deferTo k xs => .deferTo k (xs.map f)

theorem arguments (f : α → β) (p) : original (map f p) = (original p).map f := by
  cases p <;> simp [map,original]

def ordinary (kind op : String) (xs : List α) : Recipe α :=
  match xs with
  | [] => if ["Ident","Literal","Implicit"].contains kind then .strict [] [] []
    else .deferTo .malformed []
  | [x] =>
    if kind == "ImplicitSelector" then .strict [] [] [x]
    else if ["Paren","ExpressionStatement"].contains kind then .replace [] x
    else if ["Unary","AutoCast","Deref","Slice"].contains kind then .strict [] [x] []
    else .deferTo .malformed [x]
  | [x,y] =>
    if kind == "Binary" && op == "||" then .gate true x y
    else if kind == "Binary" && op == "&&" then .gate false x y
    else if ["Binary","Index","Slice"].contains kind then .strict [] [x,y] []
    else if ["Selector","TypeAssertion"].contains kind then .strict [] [x] [y]
    else if kind == "Cast" then .strict [x] [y] []
    else .deferTo .malformed [x,y]
  | [x,y,z] =>
    if kind == "Ternary" then .choose y x z
    else if ["MatrixIndex","Slice"].contains kind then .strict [] [x,y,z] []
    else .deferTo .malformed [x,y,z]
  | xs => .deferTo .malformed xs

def plan (n : Node) (xs : List α) : Recipe α :=
  match n.state with
  | .disabled _ => .deferTo .inactive xs
  | .pending _ => .deferTo .pending xs
  | .invalid _ => .deferTo .malformed xs
  | .enabled =>
    if n.method then
      match xs with
      | [s,c] => .replace [s] c
      | _ => .deferTo .malformed xs
    else if eager.contains n.row.kind then ordinary n.row.kind n.row.op xs
    else .deferTo (boundary n) xs

theorem ordered (k op) (xs : List α) : original (ordinary k op xs) = xs := by
  unfold ordinary
  repeat' first | rfl | split

theorem recovered (n) (xs : List α) : original (plan n xs) = xs := by
  unfold plan
  repeat' first | rfl | exact ordered .. | split

theorem natural (f : α → β) (n) (xs : List α) :
    plan n (xs.map f) = map f (plan n xs) := by
  have lemma1 (k op : String) (ys : List α) :
      ordinary k op (ys.map f) = map f (ordinary k op ys) := by
    match ys with
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_ =>
      simp only [List.map_cons,List.map_nil,ordinary]
      repeat' first | rfl | split
  unfold plan
  cases hs : n.state <;> dsimp only <;> try rfl
  split
  · match xs with
    | [] | [_] | [_,_] | _::_::_::_ => rfl
  · split <;> first | exact lemma1 .. | rfl

end ThorParsedPlan

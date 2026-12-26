import P3GeneralSourceLocal
import P3GeneralChecking

/- File-level statements have no declaration binder. Collect their
   own requirements even if the executable graph has no outgoing edges. -/
namespace Production.Standard.General.Source.Raw.Static
open Sequence.Fold
open ThorFrontParse (Tree)
set_option autoImplicit false

def message (u : Frontend.Unit) (t : Tree) : Option String := do
  guard ((header t).kind == "Literal" && (header t).op == "string")
  Literal.unquote (← spelling u t)

structure Test where
  directive : PartC.Site
  condition : PartC.Site
  value : Bool
  note : Option String

-- The condition must be constant at the actual site of the test.
-- Respect block and file bindings, including shadows. Check an optional
-- message even when the condition holds.
def inScope (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (bs : Lexical) (t : Tree) :
    Option Test := do
  guard ((header t).kind == "Call" && ((header t).wire.roles.lookup "ellipsis").isNone)
  let f ← child t "callee"
  guard ((header f).kind == "Directive" && (header f).name == "assert")
  let cond :: rest ← group t "args" | none
  let b ← (← scalarIn bs.frames s a a u bs.value cond).flag?
  let note ← match rest with
    | [] => some none
    | [x] => (message u x).map some
    | _ => none
  return ⟨site u f,site u cond,b,note⟩

def parseTest (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) :=
  inScope s a u (outermost s a)

def verdict (t : Test) : Preflight :=
  if t.value then .ready else .invalid ⟨"check","program-odin",t.directive,[]⟩ []

def statement (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree) : Preflight :=
  match (header t).kind with
  | "Declaration" | "Import" | "When" => .ready
  | "ExpressionStatement" =>
    match (child t "expr").bind (parseTest s a u) with
    | some test => verdict test
    | none => .incomplete
  | _ => .incomplete

def retained (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit)
    (t : Catalog.Guarded Tree) : Preflight :=
  match Catalog.active a t.path with
  | none => .incomplete
  | some active => Checks.retained active (fun _ => statement s a u t.item)

def combine {α : Type} (f : α → Preflight) (xs : List α) :=
  xs.foldr (fun x later => Checks.peers (f x) later) .ready

def page (s : Universe) (a : Catalog.Answers) (f : Page) : Preflight :=
  match items f.1 [] f.2 [] with
  | none => .incomplete
  | some xs => combine (retained s a f.1) xs

def files (s : Universe) (a : Catalog.Answers) := combine (page s a) s.files

theorem all {α : Type} {f : α → Preflight} {xs} :
    combine f xs = .ready ↔ ∀ x ∈ xs, f x = .ready := by
  induction xs with
  | nil => simp [combine]
  | cons x xs ih =>
    change Checks.peers (f x) (combine f xs) = .ready ↔ _
    rw [Checks.clean,ih]
    simp

theorem assertion {s a u t xs entry x b}
    (checked : files s a = .ready) (used : (u,t) ∈ s.files)
    (listed : items u [] t [] = some xs) (here : entry ∈ xs)
    (on : Catalog.active a entry.path = some true)
    (expr : (header entry.item).kind = "ExpressionStatement")
    (arg : child entry.item "expr" = some x) (test : parseTest s a u x = some b) :
    b.value = true := by
  have ok := all.mp checked _ used
  simp only [page,listed] at ok
  have result := all.mp ok _ here
  simpa [retained,on,Checks.retained,statement,expr,arg,test,verdict] using result

end Production.Standard.General.Source.Raw.Static

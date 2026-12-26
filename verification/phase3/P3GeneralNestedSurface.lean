import P3GeneralDisplay

/- Evaluate row initializers from left to right. Capture each header
   before entering the next initializer. A literal backing lives through
   the whole binding, including its defers. Ordinary expressions bring
   their own lifetimes and never register a new automatic release. -/
namespace Production.Standard.General.Reference.Surface.RowSource
open PartC Resolved.Core
set_option autoImplicit false

structure Capture where
  value : Expr
  enter : Expr → Expr

def temporary (p : Site) (e : Expr) (backing : Bool) : Capture :=
  let k : Callee := (p,[("row",⟨"captured",[],[]⟩)])
  if backing then
    ⟨.primitive p .view [.name k],fun body => .local [k] e
      (.ensure body (.primitive p .retire [.name k]))⟩
  else ⟨.name k,.local [k] e⟩

def existing (s : Scope) (level : Nat) (ts : Terms) : Option Capture := do
  let e ← read s ts
  guard ((← s.typeOf e) == Nested.element level false)
  return temporary (← Calls.region ts) e false

def capture (s : Scope) : Nat → Terms → Option Capture
  | 0,ts => do
    let some lit := sliceLiteral s (expression s s.here.weight) ts true | existing s 0 ts
    if lit.items.isEmpty then
      return ⟨.primitive lit.site (.initialize (.base .slice)) [],id⟩
    return temporary lit.site lit.backing true
  | n+1,ts => do
    let args := grouped s.here.weight ts
    let last ← args.getLast?
    if last.text != "{" then return ← existing s (n+1) ts
    guard (args.dropLast.isEmpty || scopedType s args.dropLast == some (.rows n false))
    let children ← (Choice.elements last.body).mapM (capture s n)
    let p ← Calls.region args
    let image : Expr := .primitive p (.literalRows n) (children.map (·.value))
    let own := temporary p image true
    return ⟨own.value,fun rest => children.foldr (fun c body => c.enter body) (own.enter rest)⟩

def literal (s : Scope) (xs : Terms) : Option OwnedBinding := do
  let name::colon::rest := xs | none
  guard (colon.text == ":" && !s.here.head.pureFn && available s name)
  let written := rest.takeWhile fun x => !["=",">"].contains x.text
  let sep::rhs := rest.drop written.length | none
  let args := grouped s.here.weight rhs
  guard (args.getLast?.any (·.text == "{"))
  let .rows n false ← scopedType s (if written.isEmpty then args.dropLast else written) | none
  let c ← capture s (n+1) args
  let locked := sep.text == ">"
  let exposed := if locked then Resolved.Tree.primitive name.site Operation.protect [c.value] else c.value
  let d : Local := ⟨(name.site,[]),.value (.rows n locked),locked⟩
  return ⟨{s with names := (name.text,d)::s.names},fun body =>
    c.enter (.local [d.key] exposed body)⟩

end Production.Standard.General.Reference.Surface.RowSource

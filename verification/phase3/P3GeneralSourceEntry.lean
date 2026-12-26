import P3GeneralSourceLookup

namespace Production.Standard.General.Source.Raw
open PartC (Site Callee)
open ThorFrontParse (Tree txt)
open Reference.Surface Sequence.Fold
set_option autoImplicit false

-- Keep the declaration, its name, its particular initializer and the
-- original tokens together. Initializers yielding several values require
-- the result-pack rule before individual slots can be selected.
structure Decl where
  unit : Frontend.Unit
  binder : Binder
  value : Tree

-- A comprehension carries a parser-only procedure node. Its loop,
-- filter and producer remain in the enclosing lexical environment.
def writtenProcedure : Tree → Bool
  | .node r _ fs _ =>
    r.kind == "Procedure" && !fs.any (fun f => f.tag == "ComprehensionBody" && f.span == r.span)

-- An anonymous procedure is a separate body obligation at its own
-- physical span. It adds no name to any file or package environment.
-- Outer file guards follow the declaration. Leave local static choices
-- to their specialization, never check both arms as active bodies.
def literalSites : Tree → List Tree
  | t@(.node r cs _ _) =>
    if ["When","WhenExpr","CompileSwitchExpr"].contains r.kind || staticSwitch t then []
    else (if writtenProcedure t then [t] else []) ++ cs.flatMap literalSites

def subjects (u : Frontend.Unit) (xs : Items) : Option (List (Catalog.Guarded Binder)) := do
  let names ← globals u xs
  let extras := xs.flatMap fun x =>
    if (header x.item).kind != "Declaration" then [] else
    let literals := (children x.item).flatMap fun c =>
      -- A top-level named procedure is already checked at its name.
      if !variableGroup x.item && writtenProcedure c &&
          (group x.item "values").any (·.any (·.span == c.span)) then
        (children c).flatMap literalSites
      else literalSites c
    literals.map fun t => Catalog.Guarded.mk x.path
      (Binder.mk ⟨"",site u t,.fileOnly,[]⟩ t 0)
  return names ++ extras

def declared (s : Universe) (a : Catalog.Answers) (key : Site) : Option Decl := do
  let (u,t) ← Opened.unique s.userFiles (fun page => path page.1 == key.1)
  let all ← subjects u (← items u [] t [])
  let b ← Opened.unique all (·.item.entry.site == key)
  guard (Catalog.active a b.path == some true)
  if (header b.item.declaration).kind == "Procedure" then return ⟨u,b.item,b.item.declaration⟩
  let values ← group b.item.declaration "values"
  let names ← group b.item.declaration "names"
  guard (names.length == values.length)
  return ⟨u,b.item,← values[b.item.slot]?⟩

theorem ownSlot {s a key d} (ok : declared s a key = some d) :
    d.binder.entry.site = key ∧
      (((header d.binder.declaration).kind = "Procedure" ∧ d.value = d.binder.declaration) ∨
      ((header d.binder.declaration).kind ≠ "Procedure" ∧
        ∃ vs, group d.binder.declaration "values" = some vs ∧ vs[d.binder.slot]? = some d.value)) := by
  simp only [declared,bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨⟨u,t⟩,_,_,_,_,_,b,h,_,_,ok⟩ := ok
  have same : b.item.entry.site = key := by
    unfold Opened.unique at h
    split at h
    · rename_i eq
      cases h
      have mem := List.mem_filter.mp (show b ∈ _ from eq.symm ▸ List.mem_cons_self)
      exact beq_iff_eq.mp mem.2
    · contradiction
  split at ok
  · rename_i kind
    cases ok
    exact ⟨same,.inl ⟨beq_iff_eq.mp kind,rfl⟩⟩
  · rename_i named
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨vs,atDecl,_,_,_,_,_,val,rfl⟩ := ok
    exact ⟨same,.inr ⟨by simpa using named,vs,atDecl,val⟩⟩

-- Only a procedure *literal* produces a declaration here. A variable,
-- alias or overload group holding a callback is not a procedure body.
def Decl.routine (d : Decl) : Option (Tree × Tree) := do
  guard (!variableGroup d.binder.declaration && (header d.value).kind == "Procedure")
  return (← child d.value "type",← child d.value "body")

def details : Tree → ThorFrontParse.Details
  | .node _ _ _ info => info

-- Some syntax nodes share the same exported kind for proc and fn.
-- Use the original introducing token, independent of inline directives.
def pureKind (u : Frontend.Unit) (t : Tree) : Option Bool := do
  guard ((header t).kind == "ProcedureType")
  match txt (← u.pieces.find? (·.pos == t.span.1)) with
  | "fn" => return true
  | "proc" => return false
  | _ => none

def convention (t : Tree) :=
  ((details t).attributes.lookup "calling_convention").getD "odin"

-- Select executable main from the requested package's own active
-- declarations. Neither an import named main nor a homonym in another
-- package can select the entry. Leave alternative entry modes separate.
def mainKey (s : Universe) (a : Catalog.Answers) (dir : String) : Option Callee := do
  guard (ready s.project a)
  let unit ← Opened.unique s.project.units (·.path == dir)
  guard (unit.name == "main")
  let name ← Opened.unique (Catalog.contents a unit).contents.active (·.name == "main")
  return (name.site,[])

end Production.Standard.General.Source.Raw

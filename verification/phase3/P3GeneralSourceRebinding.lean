import P3GeneralSourceJobs

/- File-level constants can be needed before every conditional declaration
   is known. Preserve the active bindings, including the absence of a
   shadow for a predeclared name. Recheck them after each refinement. -/
namespace Production.Standard.General.Source.Raw.Initial
open Sequence.Fold
open ThorFrontParse (Tree)
set_option autoImplicit false

-- Keep the actual catalog unchanged. Give the existing resolver a
-- projection containing just the questions answered so far. An undecided
-- declaration cannot provide a positive hit or a final negative answer.
def visible (a : Catalog.Answers) (f : Catalog.File) : Catalog.File :=
  { f with
    entries := f.entries.filter fun x => (Catalog.active a x.path).isSome
    imports := f.imports.filter fun x => (Catalog.active a x.path).isSome }

def view (s : Universe) (a : Catalog.Answers) : Universe :=
  let us := s.project.units.map fun u => {u with files := u.files.map (visible a)}
  { s with project := {s.project with units := us} }

theorem positive {a f x} (live : x ∈ Catalog.present a (visible a f).entries) :
    ∃ g ∈ f.entries, g.item = x ∧ Catalog.active a g.path = some true := by
  obtain ⟨p,mem,h⟩ := Catalog.available live
  exact ⟨_,(List.mem_filter.mp mem).1,rfl,h⟩

-- A lexical frame can shadow a file binding. Conservatively retain the
-- file answer even in that case. Imported selectors require both the
-- original namespace and the selected declaration, not just a spelling.
abbrev Answer := Option Names.Binding × Option Names.Entry

def lookup (s : Universe) (a : Catalog.Answers) (q : Catalog.UseSite) : Option Answer := do
  let y ← Catalog.locate s.project a q
  return (y.scope.lookup y.root,Catalog.resolve s.project a q)

structure Read where
  query : Catalog.UseSite
  expected : Answer

def snapshot (s : Universe) (a : Catalog.Answers) (u : Frontend.Unit) (t : Tree) :
    Option (List Read) :=
  let qs := fold (fun x (cs : Parts (List Catalog.UseSite)) =>
    let ns := ((header x).wire.groups.lookup "names").getD []
    let kept := cs.filter fun c => !ns.contains c.1.span
    (useAt u x []).toList ++ kept.flatMap Prod.snd) t
  qs.mapM fun q => do return ⟨q,← lookup s a q⟩

-- Parameter and result names are fixed by the signature. A later
-- package declaration with that spelling cannot affect their uses.
def dependencies (s : Universe) (a : Catalog.Answers) (d : Decl) : Option (List Read) := do
  let some (sig,body) := d.routine | snapshot s a d.unit d.value
  let args := (← procedureFrame d.unit d.value).earlier.map Names.Entry.name
  let signature ← snapshot s a d.unit sig
  let use ← snapshot s a d.unit body
  return signature ++ use.filter fun x => !args.contains x.query.root

-- Retain every binding read for shadow checks. Only selected external
-- entries and the installed type query have no project body to visit.
-- A collection replacement still contributes its own dependencies.
def targets (s : Universe) (seen : List Read) :=
  (seen.filterMap fun r => r.expected.2.bind fun e =>
    if Types.intrinsic s e || (Operand.external s e).isSome then none else some e.site).eraseDups

-- Uninitialized file variables have a type but no expression to
-- select with 'declared'. They can be read alongside a host job even
-- though their runtime contents cannot be an input of that job.
def readsAt (s : Universe) (a : Catalog.Answers) (k : PartC.Site) : Option (List Read) := do
  if let some d := declared s a k then
    let uses ← dependencies s a d
    if variableGroup d.binder.declaration then
      if let some t := child d.binder.declaration "type" then
        return (← snapshot s a d.unit t) ++ uses
    return uses
  let v ← (← Startup.Data.inventory s a).find? (·.key == k)
  guard v.initializer?.isNone
  snapshot s a v.unit (← v.annotation)

-- Include referenced types, defaults, signatures and bodies. Expand
-- once per declaration identity, so mutual recursion has finite support.
def closure (s : Universe) (a : Catalog.Answers) (start : List Read) :
    Option (List Read) := do
  let keys := declarations s
  let mut seen := start
  let mut left := keys
  for _ in keys do
    let next := targets s seen
    let some k := left.find? (fun k => next.contains k) | break
    seen := seen ++ (← readsAt s a k)
    left := left.erase k
  guard ((targets s seen).all fun k => keys.contains k && !left.contains k)
  return seen

structure Evidence where
  path : Catalog.Path
  reads : List Read
  decisions : Question.Decisions

def stable (s : Universe) (a : Catalog.Answers) (e : Evidence) :=
  Catalog.active a e.path == some true &&
  e.decisions.all (fun (k,b) => a k == some b) &&
  e.reads.all (fun r => lookup s a r.query == some r.expected)

theorem preserved {s a e} (ok : stable s a e) :
    Catalog.active a e.path = some true ∧
    (∀ kb ∈ e.decisions, a kb.1 = some kb.2) ∧
    ∀ r ∈ e.reads, lookup s a r.query = some r.expected := by
  simpa [stable,List.all_eq_true,and_assoc] using ok

theorem shadow {s a e r} (used : r ∈ e.reads)
    (change : lookup s a r.query ≠ some r.expected) : stable s a e = false := by
  cases h : stable s a e with
  | false => rfl
  | true => exact False.elim (change ((preserved h).2.2 r used))

end Production.Standard.General.Source.Raw.Initial

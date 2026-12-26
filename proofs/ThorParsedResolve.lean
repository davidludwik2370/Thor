import ThorParsedIndex

/- Resolve the spelling at a reconstructed tree, with an explicit answer
   for lookup failure. Search the source's enclosing frames directly,
   independent of the resolver's cached frame links and replay order. -/
namespace ThorParsedResolve
open ThorParsedIndex ThorParsedProgram ThorOccurrenceProject
open ThorOccurrenceChoice (State)
open ThorFrontCatalog (Catalog)
open ThorFrontProject (Index Answer Project fetch nearest locals globalName base resolve)
open ThorFrontLookup (Candidate matchesUse Admits)
open ThorFrontFrames (lexical)
open ThorFrontResolve (edge)
open ThorFrontFiles (Location)
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def candidates (idx : Index) (i : Nat) :=
  ((lexical idx.wire idx.wire.length i).map (locals idx i)).flatten

def search (idx : Index) (i : Nat) (name : String) :=
  (candidates idx i).find? (matchesUse name)

theorem ordered {idx i name x} :
    search idx i name = some x ↔ Admits name x ∧ ∃ pre post,
      candidates idx i = pre ++ x :: post ∧ ∀ y ∈ pre, ¬Admits name y := by
  simp [search,List.find?_eq_some_iff_append,ThorFrontLookup.admissible,
    ← Bool.not_eq_true]

theorem equivalent {idx : Index} {i} (valid : ThorFrontRoles.Ordered idx.wire)
    (within : i < idx.wire.length) (name) :
    search idx i name = nearest idx i name := by
  cases a : search idx i name with
  | some x => exact ((ThorFrontProject.nearestBinding valid within name x).mpr (ordered.mp a)).symm
  | none =>
    cases b : nearest idx i name with
    | none => rfl
    | some x =>
      have same := ordered.mpr ((ThorFrontProject.nearestBinding valid within name x).mp b)
      rw [a] at same; contradiction

def plain (c : Catalog) (p : Project) (f : Nat) (idx : Index) (i : Nat) (name : String) :
    Answer := do
  if let some b := search idx i name then return (f,b.declaration,b.slot)
  let h ← c.hs[f]?
  globalName c p f h.source.dir name false

theorem shadow {c p f idx i name b} (hit : search idx i name = some b) :
    plain c p f idx i name = some (f,b.declaration,b.slot) := by simp [plain,hit]

theorem localAnswer {idx : Index} {i r} (order : ThorFrontRoles.Ordered idx.wire)
    (atRow : idx.wire[i]? = some r) (c p f name) :
    plain c p f idx i name = base c p f idx i name := by
  simp only [plain,base,equivalent order (List.getElem?_eq_some_iff.mp atRow).choose]
  cases nearest idx i name <;> rfl

def named (c : Catalog) (p : Project) (f i : Nat) (idx : Index)
    (r : ThorIndexFrontend.Row) : Answer := do
  let h ← c.hs[f]?
  if r.kind == "Selector" then
    let a ← edge idx.edges i "expr"
    let obj ← idx.wire[a]?
    guard (obj.kind == "Ident" && (plain c p f idx a obj.name).isNone)
    let field ← idx.wire[← edge idx.edges i "field"]?
    let e ← h.imports.find? (fun e => e.alias == obj.name && e.alias != "_")
    globalName c p f e.dir field.name true
  else
    guard ((r.kind == "Ident" || r.kind == "PolyType") && r.name != "_" && !r.name.isEmpty)
    if let some b := plain c p f idx i r.name then return b
    h.imports.findSome? fun e =>
      if e.opened || e.picks.contains r.name then globalName c p f e.dir r.name true else none

theorem byName {c p f i idx r} (order : ThorFrontRoles.Ordered idx.wire)
    (atFile : fetch p f = some idx) (atRow : idx.wire[i]? = some r) :
    named c p f i idx r = resolve c p (f,i) := by
  simp only [named,resolve,atFile,atRow,bind,Option.bind_some]
  cases head : c.hs[f]? with
  | none => rfl
  | some h =>
    simp only [Option.bind_some]
    split
    · cases e : edge idx.edges i "expr" with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        cases u : idx.wire[a]? with
        | none => rfl
        | some o => simp only [Option.bind_some,localAnswer order u]
    · rw [localAnswer order atRow]; cases base c p f idx i r.name <;> rfl

def point (c : Catalog) (site : Location) : Option (State × Answer) := do
  let fs ← files c
  let (_,_,.parsed a) ← (project c)[site.1]? | none
  let n ← (decode (atSite a site.2)).info
  let p := ThorSemanticScope.project fs
  let idx ← fetch p site.1
  return (n.state,if n.state == .enabled then named c p site.1 site.2 idx n.row else none)

theorem addressed {c fs f i idx r} (run : files c = some fs)
    (entry : fetch (ThorSemanticScope.project fs) f = some idx) (row : idx.wire[i]? = some r) :
    ∃ h a node, c.hs[f]? = some h ∧ (project c)[f]? = some (f,h.source,.parsed a) ∧
      (decode (atSite a i)).info = some node ∧ node.site = (f,i) ∧ node.row = r ∧
      point c (f,i) = some (node.state,if node.state == .enabled then
        resolve c (ThorSemanticScope.project fs) (f,i) else none) := by
  obtain ⟨h,a,pos,seen,rfl⟩ := origin run entry
  obtain ⟨n,orig,site,same,_⟩ := shape pos seen row
  have ord := ThorFrontResolve.ordered (ThorOccurrenceProject.parsed pos seen).2.2.2.1
  refine ⟨h,a,n,pos,seen,orig,site,same,?_⟩
  simp [point,run,seen,orig,entry,same,byName ord entry row]

end ThorParsedResolve

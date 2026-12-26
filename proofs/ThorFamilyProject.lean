import ThorFamilyFrontend
import ThorFamilySelection

/- The single-file semantic reader and the directory project resolver
   build their environments separately. Prove the latter does not drop
   a binding or override the former's successful lexical lookup. -/
namespace ThorFamilyProject
open ThorFamilyRegistry
open ThorFamilyDeclarations (catalog)
open ThorFamilyReader (file)
open ThorFamilyWire (packet)
open ThorScalar (File admissible)
open ThorFrontFrames (tag query)
open ThorFrontProject (enabled permitted index nearest resolve base globalName surface)
open ThorFamilyLookup (table answer)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def project (lib f) := ThorSemanticScope.project (ThorFamilyFrontend.project lib f)
def idx (lib f) := index (catalog lib f) 0 (packet lib f)
def lookup (lib f n) := resolve (catalog lib f) (project lib f) (0,n)
def slot (lib f n) := ThorSemanticSites.target (file lib f) n
def lift (s : Option (Nat × Nat)) : ThorFrontProject.Answer := s.map (0,·)

theorem noWhen (lib f j) : tag (wire lib f) j ≠ "When" := by
  have body (p x xs i up) : ∀ r ∈ ThorFamilyRows.body p x xs i up, r.kind ≠ "When" := by
    induction xs generalizing p x i with
    | nil => simp [ThorFamilyRows.body,ThorFamilyRows.ident]
    | cons a as ih =>
      rw [ThorFamilyRows.body,List.forall_mem_append]
      exact ⟨by simp [ThorFamilyRows.binding,ThorFamilyRows.ident],ih _ _ _⟩
  have all : ∀ r ∈ wire lib f, r.kind ≠ "When" := by
    rw [wire,input,ThorFamilyWire.resolved,ThorFamilyRows.rows]
    simp only [List.forall_mem_append]
    refine ⟨⟨?_,body _ _ _ _ _⟩,?_⟩
    · cases lib <;> simp [ThorFamilyRows.header,ThorFamilyRows.ident]
    · cases lib <;> simp [ThorFamilyRows.entry,ThorFamilyRows.ident]
  cases e : (wire lib f)[j]? with
  | none => simp [tag,e]
  | some r => simpa [tag,e] using all r (List.mem_of_getElem? e)

theorem active (lib f b) : enabled (catalog lib f) 0 (wire lib f) b = true := by
  apply List.all_eq_true.mpr
  intro j _
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro d hd
    have h : d.path = [] := by
      cases lib <;> simp [catalog,ThorFamilyDeclarations.defs] at hd
      · rcases hd with rfl|rfl <;> rfl
      · subst d; rfl
    simp [ThorFrontFiles.active,h]
  · simp [permitted,noWhen]

theorem same (lib f) : (idx lib f).bindings = table (input lib f) :=
  List.filter_eq_self.mpr (fun b _ => active lib f b)

theorem registered {lib f} (ok : admissible lib f) :
    (idx lib f).bindings = ThorFamilyBindings.entries lib f :=
  (same lib f).trans (ThorFamilyBindings.registered ok)

theorem nearestSlot {lib f n r} (row : (wire lib f)[n]? = some r)
    (id : r.kind = "Ident") (width : r.span.1 < r.span.2) :
    (nearest (idx lib f) n r.name).map (fun c => (c.declaration,c.slot)) = slot lib f n := by
  change _ = answer (input lib f) n
  rw [ThorFamilyLookup.observed row id width,ThorFrontResolve.matchingSearch]
  unfold nearest query ThorFrontProject.locals
  rw [same]
  rfl

theorem direct {lib f n r} (row : (wire lib f)[n]? = some r)
    (id : r.kind = "Ident") (real : r.name ≠ "_") (ne : r.name.isEmpty = false) :
    lookup lib f n = base (catalog lib f) (project lib f) 0 (idx lib f) n r.name := by
  have fetched : ThorFrontProject.fetch (project lib f) 0 = some (idx lib f) := rfl
  have head : (catalog lib f).hs[0]? = some (ThorFamilyCatalog.header lib f) := rfl
  have atRow : (idx lib f).wire[n]? = some r := row
  simp only [lookup,resolve,fetched,Option.bind_eq_bind,Option.bind_some,atRow,head,id,ne,
    bne_iff_ne.mpr real,guard]
  cases base (catalog lib f) (project lib f) 0 (idx lib f) n r.name <;> rfl

theorem found {lib f n r k} (row : (wire lib f)[n]? = some r)
    (id : r.kind = "Ident") (width : r.span.1 < r.span.2)
    (real : r.name ≠ "_") (ne : r.name.isEmpty = false) (hit : slot lib f n = some k) :
    lookup lib f n = some (0,k) := by
  have h := (nearestSlot row id width).trans hit
  rw [direct row id real ne,base]
  obtain ⟨c,eq,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [eq]; rfl

theorem absent {lib f n r} (ok : admissible lib f) (row : (wire lib f)[n]? = some r)
    (id : r.kind = "Ident") (width : r.span.1 < r.span.2)
    (real : r.name ≠ "_") (ne : r.name.isEmpty = false) (miss : slot lib f n = none)
    (other : label f.symbol ≠ r.name) (noMain : "main" ≠ r.name) :
    lookup lib f n = none := by
  have h := (nearestSlot row id width).trans miss
  have empty := Option.map_eq_none_iff.mp h
  have surfaceEq : surface (catalog lib f) = ThorFamilyDeclarations.defs lib f := by
    change _ ++ [] = _
    exact List.append_nil _
  have a := ok
  simp only [admissible,Bool.and_eq_true_iff] at a
  have spell : ThorFrontRead.str (ThorFamilyWords.token f.symbol (ThorFamilyLex.symbolAt lib f)) =
      label f.symbol := by
    have small := ThorFamilyWords.small (ThorFamilyLex.whole a.1.1.1.1.2)
    simp [label,ThorFrontParse.txt,ThorFrontLex.decode,ThorFamilyWords.token,small,
      ThorFrontRead.str]
  rw [direct row id real ne,base,empty]
  have no : ThorFrontFiles.lookup (catalog lib f).flags ⟨0,"input",r.name,false⟩
      (surface (catalog lib f)) = none := by
    rw [surfaceEq]
    cases lib <;> simp [ThorFrontFiles.lookup,ThorFrontFiles.here,ThorFrontFiles.shared,
      ThorFrontFiles.named,ThorFamilyDeclarations.defs,spell,other,noMain]
  change (ThorFrontFiles.lookup _ ⟨0,"input",r.name,false⟩ _).bind (ThorFrontProject.target _) = none
  rw [no]; rfl

end ThorFamilyProject

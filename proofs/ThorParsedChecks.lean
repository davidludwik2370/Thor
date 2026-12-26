import ThorParsedFit

/- B4. Use the selected project, including disabled file holes, for every
   use in every body. The local checker consumes local slots. Imported
   targets are kept outside its arena so they cannot be mistaken for an
   unrelated local declaration or a builtin. Project checks retain all
   three components of the address. -/
namespace ThorParsedChecks
open ThorSemanticSites
open ThorFrontProject (Project Answer resolve)
open ThorFrontCatalog (Catalog)
open ThorTyped (Site)
open ThorFrontResolve (Observation)
set_option maxRecDepth 9000
set_option maxHeartbeats 2100000

def restrictTo (f bound : Nat) (t : Answer) :=
  t.map fun (j,d,x) => if j == f then (d,x) else (bound,bound)

def view (c : Catalog) (p : Project) (f : Nat) (a : ThorOccurrenceProject.File) : File :=
  let w := ThorSyntaxPacket.assemble a.packet
  let rows := w.2.1
  let obs := (List.range rows.length).map fun i =>
    ((rows[i]?.map (·.kind)).getD "",ThorFrontFrames.lexical rows rows.length i,
      restrictTo f rows.length (resolve c p (f,i)),w.2.2[i]?.getD ⟨[],[]⟩)
  ⟨a.source.raw,w,obs⟩

def sheet (c : Catalog) (p : Project) (f : Nat) : Option File := do
  let (_,_,.parsed a) ← (ThorOccurrenceProject.project c)[f]? | none
  return view c p f a

theorem localTable {c p f a i} (lt : i < (view c p f a).w.length) :
    target (view c p f a) i = restrictTo f (view c p f a).w.length (resolve c p (f,i)) := by
  change i < (ThorSyntaxPacket.assemble a.packet).2.1.length at lt
  simp [target,view,File.w,List.getElem?_eq_getElem (by simpa using lt : i < (List.range (ThorSyntaxPacket.assemble a.packet).2.1.length).length)]

theorem imported {c p f a i j d x} (lt : i < (view c p f a).w.length)
    (found : resolve c p (f,i) = some (j,d,x)) (other : j ≠ f) :
    let u := view c p f a
    target u i = some (u.w.length,u.w.length) ∧
    (∀ nm, builtin u i nm = false) ∧ u.w[u.w.length]? = none := by
  simp [builtin,localTable lt,found,restrictTo,other]

theorem sameFile {c p f a i d x} (lt : i < (view c p f a).w.length)
    (found : resolve c p (f,i) = some (f,d,x)) :
    target (view c p f a) i = some (d,x) := by simp [localTable lt,found,restrictTo]

def location (f : Nat) (u : File) (i : Nat) : Site := {site u i with file := f}

def issue (f : Nat) (e : ThorPermitFlow.Issue) : ThorPermitFlow.Issue :=
  {e with site := {e.site with file := f}, origin := {e.origin with file := f}}

theorem source {c fs f idx} (built : ThorParsedIndex.files c = some fs)
    (fetch : ThorFrontProject.fetch (ThorSemanticScope.project fs) f = some idx) :
    ∃ a, sheet c (ThorSemanticScope.project fs) f = some (view c (ThorSemanticScope.project fs) f a) ∧
      idx = ThorFrontProject.index c f a.packet.1 ∧
      (view c (ThorSemanticScope.project fs) f a).w = idx.wire := by
  obtain ⟨_,a,_,pos,rfl⟩ := ThorParsedIndex.origin built fetch
  exact ⟨a,by simp [sheet,pos],rfl,rfl⟩
end ThorParsedChecks

import ThorParsedProgram
import ThorSemanticCalls

/- Replace the independently supplied project index with the occurrences
   and forms of the selected files. Preserve holes and failed file reads. -/
namespace ThorParsedIndex
open ThorOccurrenceProject ThorParsedProgram ThorParsedTree
open ThorFrontCatalog (Catalog)
open ThorFrontProject (index Index fetch)
open ThorFrontResolve (rows)
open ThorSemanticScope (Files cold)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

abbrev Slot := Option (Index × ThorFrontGrammar.Details)
abbrev Unit := Nat × ThorFrontDiscovery.Entry × Read

def fromFile (c : Catalog) (u : Unit) : Option Slot :=
  match u.2.2 with
  | .inactive => some none
  | .parsed file => some (some (index c u.1 file.packet.1,file.packet.2))
  | _ => none

def files (c : Catalog) := (project c).mapM (fromFile c)

theorem perFile (c : Catalog) (f h) :
    fromFile c (f,h.source,read f c.flags h) = ThorSemanticScope.loadFile cold c f h := by
  cases on : h.active with
  | false => simp [fromFile,ThorOccurrenceProject.read,ThorSemanticScope.loadFile,on]
  | true =>
    cases r : ThorSemanticScope.readFile h.source.name h.source.raw with
    | none => simp [ThorOccurrenceProject.read,on,r,fromFile,ThorSemanticScope.loadFile,cold]
    | some p =>
      cases valid : ThorFrontResolve.valid h.source.raw (rows p.1.input) <;>
        simp [ThorOccurrenceProject.read,on,r,fromFile,ThorSemanticScope.loadFile,cold,valid,build,
          ThorSyntaxPacket.assemble,guard,ThorSemanticScope.restore,index] <;> rfl

theorem projects (c) : files c = ThorSemanticScope.load cold c := by
  unfold files project ThorSemanticScope.load
  generalize c.hs.zipIdx = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨h,f⟩; simp only [List.map_cons,List.mapM_cons,ih,perFile]

theorem loaded {c fs} (run : files c = some fs) :
    ThorFrontProject.collect c = some (ThorSemanticScope.project fs) :=
  ThorSemanticScope.indexed ((projects c).symm.trans run)

theorem lookup {c fs f h a} (run : files c = some fs)
    (pos : c.hs[f]? = some h) (seen : (project c)[f]? = some (f,h.source,.parsed a)) :
    fetch (ThorSemanticScope.project fs) f = some (index c f a.packet.1) := by
  obtain ⟨x,hx,hf⟩ := ThorSemanticScope.atFile ((projects c).symm.trans run) pos
  rw [(ThorOccurrenceReceipt.indexed pos seen).1] at hf
  cases hf
  simp [fetch,ThorSemanticScope.project,hx]

theorem shape {c : Catalog} {f : Nat} {h a}
    (pos : c.hs[f]? = some h) (seen : (project c)[f]? = some (f,h.source,.parsed a))
    {i r} (hit : (index c f a.packet.1).wire[i]? = some r) :
    ∃ n, (decode (atSite a i)).info = some n ∧ n.site = (f,i) ∧ n.row = r ∧
      (decode (atSite a i)).children.map Tree.id = ThorOccurrenceScope.childIds
        (index c f a.packet.1).wire i := by
  have m := ThorParsedTree.parsed pos seen (List.getElem?_eq_some_iff.mp hit).choose
  have ord : a.ordinal = f := by rw [(ThorOccurrenceProject.parsed pos seen).2.2.2.2]; rfl
  rw [atSite,recovers]
  have kids := (tracked m).2.2.2.1
  generalize readTree a i = t at m kids ⊢
  cases m with
  | @here _ n ts _ site row _ _ =>
    rw [ord] at site
    exact ⟨n,rfl,site,Option.some.inj (row.symm.trans hit),kids⟩

-- Reverse direction. Every populated resolver slot in the derived table
-- comes from a single parsed file with matching source and ordinal.
theorem origin {c fs f idx} (run : files c = some fs)
    (hit : fetch (ThorSemanticScope.project fs) f = some idx) :
    ∃ h a, c.hs[f]? = some h ∧ (project c)[f]? = some (f,h.source,.parsed a) ∧
      idx = index c f a.packet.1 := by
  have len : fs.length = c.hs.length := by
    unfold files at run
    apply Eq.trans _ (allFiles c).2
    generalize project c = xs at run ⊢
    clear hit
    induction xs generalizing fs with
    | nil => simp at run; simp [run]
    | cons x xs ih =>
      simp only [List.mapM_cons,bind,Option.bind_eq_some_iff] at run
      obtain ⟨_,_,ys,hy,e⟩ := run
      cases e
      simp [ih hy]
  have lt : f < c.hs.length := by
    obtain ⟨_,someFile,_⟩ := Option.bind_eq_some_iff.mp hit
    have lt := (List.getElem?_eq_some_iff.mp someFile).choose
    simpa [ThorSemanticScope.project,len] using lt
  let h := c.hs[f]
  have pos : c.hs[f]? = some h := List.getElem?_eq_getElem lt
  obtain ⟨x,hx,hf⟩ := ThorSemanticScope.atFile ((projects c).symm.trans run) pos
  rw [← perFile] at hf
  cases input : read f c.flags h <;> rw [input] at hf <;> simp [fromFile] at hf
  · subst x; simp [fetch,ThorSemanticScope.project,hx] at hit
  · rename_i a
    subst x
    simp [fetch,ThorSemanticScope.project,hx] at hit
    exact ⟨h,a,pos,by simp [byFile,pos,input],hit.symm⟩

end ThorParsedIndex

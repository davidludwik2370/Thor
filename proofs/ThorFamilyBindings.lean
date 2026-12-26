import ThorFamilySignature

/- Compute the entire declaration table. Account separately for the
   library's export attribute and the application's second procedure. -/
namespace ThorFamilyBindings
open ThorIndexFrontend (resolveEdges)
open ThorFrontFrames
open ThorFrontResolve (Binding links ids)
open ThorFamilyRoles
open ThorFamilyRegistry
open ThorFamilyLocals (locals)
open ThorFamilySignature (param)
open ThorFamilyLookup (table)
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def symbol (lib : Bool) (f : File) : Binding := ⟨0,1,o lib-1,label f.symbol⟩
def mainId (lib : Bool) (f : File) := o lib+10+(f.steps.length*5+2)
def globals (lib : Bool) (f : File) : List Binding :=
  if lib then [] else [⟨0,mainId lib f,mainId lib f+1,"main"⟩]

def entries (lib : Bool) (f : File) :=
  symbol lib f :: param lib f ::
    (locals (o lib+9) (o lib+10) f.steps ++ globals lib f)

theorem rootOpen (lib f) : opensAt (wire lib f) 0 = true := by
  have root := (segments lib f).1.get 0 rfl
  simp only [Nat.zero_add] at root
  unfold opensAt
  rw [show tag (wire lib f) 0 = "File" by simp [tag,root]]; rfl

theorem top {lib f} (ok : admissible lib f) :
    (links (input lib f))[1]? =
      some ⟨[],[("attributes",if lib then [2] else []),("names",[o lib-1]),("values",[o lib])]⟩ := by
  have order := ordered ok
  have site := (segments lib f).1
  have h1 := site.get 1 rfl
  simp only [Nat.zero_add] at h1
  cases lib
  · have h2 := site.get 2 rfl
    have h3 := site.get 3 rfl
    simp only [Nat.zero_add] at h2 h3
    have n := adjacent (o:=1) order h2 rfl
    have v := second (o:=1) order h2 h3 rfl (by
      intro eq; have e := congrArg Prod.fst eq
      dsimp only [ThorFamilyRows.ident,ThorFrontParse.extent,ThorFamilyWords.token] at e; omega)
    simp only [ThorFamilyRows.ident] at n
    refine (link (p:=input false f) (w:=wire false f) rfl h1 (by simp)).trans ?_
    simp only [resolveEdges,List.map_cons,List.filterMap_cons,n,v]
    rfl
  · have h2 := site.get 2 rfl
    have h3 := site.get 3 rfl
    have h4 := site.get 4 rfl
    have h5 := site.get 5 rfl
    simp only [Nat.zero_add] at h2 h3 h4 h5
    have a := adjacent (o:=1) order h2 rfl
    have n := child (o:=1) order h4 rfl (by
      intro j lo hi y hy
      have choices : j = 2 ∨ j = 3 := by omega
      rcases choices with rfl | rfl
      all_goals first | rw [h2] at hy | rw [h3] at hy | rw [h4] at hy
      all_goals cases hy
      all_goals intro eq; have e := congrArg Prod.fst eq
      all_goals simp [ThorFamilyRows.ident,ThorFrontParse.extent,ThorFamilyWords.token,
        ThorFrontGrammar.tok,ThorFamilyLex.symbolAt,ThorScalar.afterPackage,ThorScalar.ascii] at e <;> omega)
    have v := child (o:=1) order h5 rfl (by
      intro j lo hi y hy
      have choices : j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases choices with rfl | rfl | rfl
      all_goals first | rw [h2] at hy | rw [h3] at hy | rw [h4] at hy
      all_goals cases hy
      all_goals intro eq; have e := congrArg Prod.fst eq
      all_goals simp [ThorFamilyRows.ident,ThorFrontParse.extent,ThorFamilyWords.token,
        ThorFrontGrammar.tok,ThorFamilyLex.symbolAt,ThorScalar.afterPackage,ThorScalar.ascii] at e <;> omega)
    simp only [ThorFamilyRows.ident] at n
    refine (link (p:=input true f) (w:=wire true f) rfl h1 (by simp)).trans ?_
    simp only [ite_true,resolveEdges,List.map_cons,List.filterMap_cons,n,a,v]
    rfl

theorem first {lib f} (ok : admissible lib f) :
    scan (wire lib f) (links (input lib f)) 0 (o lib) = [symbol lib f] := by
  have order := ordered ok
  have s := (segments lib f).1
  have names : ids (links (input lib f)) 1 = [o lib-1] := by rw [ids,top ok]; rfl
  have h := ok
  simp only [admissible,Bool.and_eq_true_iff] at h
  have ne := real h.1.1.1.1.2
  have d := s.get 1 rfl
  simp only [Nat.zero_add] at d
  have a := decl (l:=links (input lib f)) order d rfl rfl (rootOpen lib f)
  have z := quiet (s.get 0 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
  simp only [Nat.zero_add] at z
  cases lib
  · have n := s.get 2 rfl
    have b := named a (by simp [tag,d]) names n rfl ne.1 ne.2.1
    have x := quiet n (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    simp only [Nat.zero_add] at x
    simp only [show o false = 3 from rfl,scan,List.range'_succ,List.flatMap_cons,z,b,x]; rfl
  · have n := s.get 4 rfl
    have b := named a (by simp [tag,d]) names n rfl ne.1 ne.2.1
    have x := quiet n (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    have y := quiet (s.get 2 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    have q := quiet (s.get 3 rfl) (by intro w t l k h; rw [ThorFrontResolve.owner,h]; rfl)
    simp only [Nat.zero_add] at x y q
    simp only [show o true = 5 from rfl,scan,List.range'_succ,List.flatMap_cons,z,b,x,y,q]; rfl

theorem registered {lib f} (ok : admissible lib f) : table (input lib f) = entries lib f := by
  have count : (wire lib f).length =
      o lib+10+(f.steps.length*5+2)+(if lib then 0 else 6) := by
    rw [wire,input,ThorFamilyWire.resolved,ThorFamilyRows.size]
    cases lib <;> simp [o] <;> omega
  have last : scan (wire lib f) (links (input lib f)) (mainId lib f)
      (if lib then 0 else 6) = globals lib f := by
    cases lib
    · exact ThorFamilyLocals.ending (ordered ok) (rootOpen false f) (segments false f).2.2
    · rfl
  have localsEq := ThorFamilyLocals.registrations (ordered ok) (ThorFamilySignature.blockOpen lib f)
    (Bool.and_eq_true_iff.mp ok).2 (segments lib f).2.1
  unfold mainId at last
  rw [allRows,count,ThorFamilyRegistry.split,Nat.zero_add,last,
    ThorFamilyRegistry.split,Nat.zero_add,localsEq,ThorFamilyRegistry.split,
    Nat.zero_add,first ok,ThorFamilySignature.registered ok]
  rfl

end ThorFamilyBindings

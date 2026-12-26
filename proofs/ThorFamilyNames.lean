import ThorFamilyAttribute

namespace ThorFamilyNames
open ThorFamilyRegistry
open ThorFamilyProject (slot lookup lift)
open ThorFamilyBindings (mainId symbol)
open ThorFamilySignature (param)
open ThorFamilyWords (token)
open ThorFamilyScope (Path passive)
open ThorFamilyLookup (table fieldSite)
open ThorFamilyRead (lengthOf)
open ThorFrontResolve (Binding links ids edge interval)
open ThorFrontFrames (tag)
open ThorScalar (File admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

def Both (lib f n goal) := slot lib f n = goal ∧ lookup lib f n = lift goal

theorem selfName {lib f n r ps fs} {b : Binding} (ok : admissible lib f)
    (row : (wire lib f)[n]? = some r) (id : r.kind = "Ident")
    (width : r.span.1 < r.span.2) (real : r.name ≠ "_") (ne : r.name.isEmpty = false)
    (path : Path (wire lib f) n ps fs)
    (bound : b ∈ table (input lib f)) (text : r.name = b.text) (frame : b.frame ∈ fs)
    (kind : tag (wire lib f) b.decl = "Declaration" ∨ tag (wire lib f) b.decl = "Field")
    (inside : n ∈ ids (links (input lib f)) b.decl)
    (clean : ∀ j ∈ ps, tag (wire lib f) j ≠ "Field" ∨
      fieldSite (wire lib f) (links (input lib f)) n j = false) :
    Both lib f n (some (b.decl,b.nameId)) := by
  have hi := (List.getElem?_eq_some_iff.mp row).choose
  have found := ThorFamilyLookup.selected (p:=input lib f) (ordered ok) row id width path
    (ThorFamilyUnique.names ok).1 bound text frame
    (ThorFamilyLookup.visible _ (path.parents _ hi) kind clean (Or.inr inside)
      (Or.inr (Or.inr (Or.inr inside))))
  exact ⟨found,ThorFamilyProject.found row id width real ne found⟩

theorem function {lib f} (ok : admissible lib f) :
    Both lib f (o lib-1) (some (1,o lib-1)) := by
  have h := ok
  simp only [admissible,Bool.and_eq_true_iff] at h
  have valid := h.1.1.1.1.2
  have s := (segments lib f).1
  have z := s.get 0 rfl
  have d := s.get 1 rfl
  simp only [Nat.zero_add] at z d
  have n : (wire lib f)[o lib-1]? =
      some (ThorFamilyRows.ident (token f.symbol (ThorFamilyLex.symbolAt lib f)) 1) := by
    cases lib
    · exact s.get 2 rfl
    · exact s.get 4 rfl
  have root := ThorFamilyScope.root z rfl
  have dec := passive (ordered ok) d rfl root (by intros; rfl)
  have path := passive (ordered ok) n rfl dec (by intros; rfl)
  refine selfName (b:=symbol lib f) ok n rfl (lengthOf valid _ _) (real valid).2.1
    (real valid).1 path ?_ rfl List.mem_cons_self (Or.inl ?_) ?_ ?_
  · rw [ThorFamilyBindings.registered ok]; exact List.mem_cons_self
  · simp [symbol,tag,d]
  · rw [symbol,ids,ThorFamilyBindings.top ok]; exact List.mem_cons_self
  · simp [tag,z,d]

theorem parameter {lib f} (ok : admissible lib f) :
    Both lib f (o lib+4) (some (o lib+3,o lib+4)) := by
  have h := ok
  simp only [admissible,Bool.and_eq_true_iff] at h
  have valid := h.1.1.1.2
  have s := ThorFamilySignature.segment lib f
  have n := s.get 4 rfl
  have path := passive (ordered ok) n rfl (ThorFamilySignature.paths ok).2 (by intros; rfl)
  have l := (ThorFamilySignature.roleLinks ok).2.2.1
  refine selfName (b:=param lib f) ok n rfl (lengthOf valid _ _) (real valid).2.1
    (real valid).1 path ?_ rfl (by simp [param]) (Or.inr ?_) ?_ ?_
  · exact (ThorFamilyRead.start ok).mem
  · simp [param,tag,s.get 3 rfl]
  · rw [param,ids,l]; exact List.mem_cons_self
  · intro j m
    rcases List.mem_cons.mp m with rfl|m
    · right
      have ty : edge (links (input lib f)) (o lib+3) "type" = some (o lib+5) := by rw [edge,l]; rfl
      have no : edge (links (input lib f)) (o lib+3) "default" = none := by rw [edge,l]; rfl
      simp [fieldSite,ty,no,interval,n,s.get 5 rfl,ThorFamilyRows.ident,ThorFrontParse.extent,token,ThorFrontGrammar.tok]
      omega
    left
    rcases List.mem_cons.mp m with rfl|m
    · simp [tag,s.get 2 rfl]
    rcases List.mem_cons.mp m with rfl|m
    · simp [tag,s.get 1 rfl]
    exact ThorFamilyRead.cleanTail j (List.mem_cons_of_mem _ m)

theorem entry {f} (ok : admissible false f) :
    let i := mainId false f
    Both false f (i+1) (some (i,i+1)) := by
  let i := mainId false f
  let b : Binding := ⟨0,i,i+1,"main"⟩
  have bound : b ∈ table (input false f) := by
    rw [ThorFamilyBindings.registered ok]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have z := (segments false f).1.get 0 rfl
  simp only [Nat.zero_add] at z
  have s := (segments false f).2.2
  change ThorFamilyRoles.Segment _ i (ThorFamilyRows.entry _ i) at s
  have d := s.get 0 rfl
  simp only [Nat.add_zero] at d
  have n := s.get 1 rfl
  have root := ThorFamilyScope.root z rfl
  have dec := passive (ordered ok) d rfl root (by intros; rfl)
  have path := passive (ordered ok) n rfl dec (by intros; rfl)
  refine selfName ok n rfl (Nat.lt_add_of_pos_right (by exact of_decide_eq_true rfl))
    (by exact of_decide_eq_true rfl) rfl path bound rfl List.mem_cons_self (Or.inl ?_) ?_ ?_
  · change tag _ i = _; simp [tag,d]
  · have first := ThorFamilyRoles.adjacent (ordered ok) n rfl
    simp only [ThorFamilyRows.ident] at first
    change i+1 ∈ ids _ i
    rw [ids,ThorFamilyRoles.link (p:=input false f) (w:=wire false f) rfl d (by simp)]
    simp only [ThorIndexFrontend.resolveEdges,List.map_cons,List.filterMap_cons,first]
    exact List.mem_cons_self
  · simp [tag,z,d]

theorem ints {lib f} (ok : admissible lib f) :
    Both lib f (o lib+5) none ∧ Both lib f (o lib+8) none := by
  have s := ThorFamilySignature.segment lib f
  have h := ok
  simp only [admissible,Bool.and_eq_true_iff] at h
  have diff := (real h.1.1.1.1.2).2.2.1
  obtain ⟨x,y⟩ := ThorFamilyUnique.intTypes ok
  have a : slot lib f (o lib+5) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp x).2
  have b : slot lib f (o lib+8) = none := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp y).2
  refine ⟨⟨a,ThorFamilyProject.absent ok (s.get 5 rfl) rfl ?_ ?_ rfl a diff ?_⟩,
    ⟨b,ThorFamilyProject.absent ok (s.get 8 rfl) rfl ?_ ?_ rfl b diff ?_⟩⟩
  all_goals first | exact of_decide_eq_true rfl | exact Nat.lt_add_of_pos_right (of_decide_eq_true rfl)

end ThorFamilyNames

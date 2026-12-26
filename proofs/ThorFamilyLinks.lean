import ThorFamilyReferences

/- Compare the complete project pass with the independent traversal trace,
   including the suffix outside the scalar block and the empty entry point. -/
namespace ThorFamilyLinks
open ThorFamilyProcedures
open ThorFamilyBindings (mainId)
open ThorFamilyReferences (ref ignored inside same)
open ThorFamilyRegistry (o wire segments ordered)
open ThorFamilyProject (idx project)
open ThorFamilyReach (key entry)
open ThorFamilyDeclarations (catalog)
open ThorFamilyTraversal (execution)
open ThorFrontProject (reference replay bodyLinks)
open ThorScalar (admissible)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem suffix {lib f} (ok : admissible lib f) :
    (List.range' (mainId lib f) (tail lib)).filterMap (ref lib f (o lib+9)) = [] := by
  cases lib
  · let b := o false+9
    have seg := endRows f
    have outside := (away (b:=b) ok (by unfold b; omega) (by unfold ThorFamilyProcedures.main mainId b; omega)).2
    have skip : ref false f b (main f+1) = none := by
      simp only [ref,reference,same,seg.get 1 rfl,Option.bind_eq_bind,Option.bind_some,
        outside,Bool.and_false]
      rfl
    change [main f,main f+1,main f+2,main f+3,main f+4,main f+5].filterMap (ref false f b) = []
    simp only [List.filterMap_cons,ignored (n:=main f) b (seg.get 0 rfl) rfl,skip,
      ignored b (seg.get 2 rfl) rfl,ignored b (seg.get 3 rfl) rfl,
      ignored b (seg.get 4 rfl) rfl,ignored b (seg.get 5 rfl) rfl]
    rfl
  · rfl

theorem names {lib f} (ok : admissible lib f) :
    (List.range (wire lib f).length).filterMap (ref lib f (o lib+9)) =
      (execution lib f).refs := by
  have middle := inside ok (segments lib f).2.1 (prev:=(o lib+3,o lib+4))
    ((ThorFamilySignature.segment lib f).get 4 rfl)
    (fun _ m => List.mem_append_left _ (List.mem_append_right _ m))
  have pre : (List.range' 0 (o lib+10)).filterMap (ref lib f (o lib+9)) = [] := by
    rw [← List.range_eq_range']
    exact ThorFamilyBodyFilter.skip (i:=idx lib f) (ordered ok) (Nat.le_refl _)
  rw [extent,List.range_eq_range',← List.range'_append,Nat.one_mul,Nat.zero_add,
    List.filterMap_append,suffix ok, List.append_nil,mainId,← List.range'_append,
    Nat.one_mul,Nat.zero_add,List.filterMap_append,pre,List.nil_append,middle]
  rfl

theorem scalar {lib f} (ok : admissible lib f) :
    bodyLinks (project lib f) (replay (catalog lib f) (project lib f)) (key lib f).proc =
      some (execution lib f).refs := by
  obtain ⟨b,s⟩ := edges ok
  change bodyLinks _ _ (0,(key lib f).proc.2) = _
  rw [ThorFamilyBodyFilter.isolated (fetched lib f) (unique lib f) b s (plain ok)]
  exact congrArg some (names ok)

theorem empty {f} (ok : admissible false f) :
    bodyLinks (project false f) (replay (catalog false f) (project false f)) (entry f).proc =
      some [] := by
  obtain ⟨b,s⟩ := mainEdges ok
  change bodyLinks _ _ (0,(entry f).proc.2) = _
  rw [ThorFamilyBodyFilter.isolated (fetched false f) (uniqueMain f) b s (plainMain ok)]
  apply congrArg some
  exact ThorFamilyBodyFilter.skip (i:=idx false f) (ordered ok)
    (by rw [same,extent]; exact Nat.le_refl _)

end ThorFamilyLinks

import ThorFamilyReviewSites
import ThorFamilyProcedures

/- Classify every row before reducing the scan to the actual procedure
   list. Both procedures are static roots, only one has a pure body. -/
namespace ThorFamilyRequests
open ThorFamilyRegistry (wire o)
open ThorFamilyReader (file)
open ThorFamilyRead (kindEq intervalEq wireEq)
open ThorFamilyReviewSites (unmarked)
open ThorFamilyAncestry (procs)
open ThorFamilyWorld (finish)
open ThorFamilyBody (close)
open ThorFamilyLex (pivot)
open ThorFrontGrammar (tok)
open ThorFrontFrames (tag)
open ThorScalar (admissible)
open ThorSemanticSites (bytesAt site target)
open ThorSemanticProgram (required requests Query)
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem procToken (p x xs) :
    tok "proc" (close p x xs+10) ∈ ThorFamilyLex.body false p x xs := by
  induction xs generalizing p x with
  | nil => simp [close,ThorFamilyLex.body,ThorFamilyLex.finish,tok]
  | cons a xs ih => exact List.mem_append_right _ (ih _ _)

theorem mainKeyword {f} (ok : admissible false f) :
    (bytesAt (file false f) (ThorFamilyProcedures.main f+2)).take 2 = [112,114] := by
  let b := finish false f
  have spelled := (ThorFamilyValid.split (ThorFamilyValid.spelled ok)).2 _
    (procToken _ _ _) (by exact fun e => nomatch e)
  change ((ThorFamilyParse.raw false f).drop (b+10)).take (b+10+4-(b+10)) =
    ThorInput.word "proc" at spelled
  rw [Nat.add_sub_cancel_left] at spelled
  rw [bytesAt,site,intervalEq,ThorFrontResolve.interval,(ThorFamilyProcedures.endRows f).get 2 rfl]
  change (((ThorFamilyParse.raw false f).drop (b+10)).take (b+19-(b+10))).take 2 = _
  rw [List.take_take,Nat.min_eq_left (by omega)]
  have h := congrArg (List.take 2) spelled
  rw [List.take_take] at h
  exact h

def pureQuery (lib : Bool) (f : ThorScalar.File) (i : Nat) : List Query :=
  if (bytesAt (file lib f) i).take 2 == ThorInput.word "fn" then [.pureBody i] else []

theorem select (lib f i) :
    required (file lib f) i =
      if tag (wire lib f) i == "Procedure" then pureQuery lib f i else [] := by
  unfold required pureQuery
  by_cases proc : tag (wire lib f) i = "Procedure" <;>
    simp [kindEq,unmarked,proc]

theorem restrict (lib f) (xs : List Nat) :
    xs.flatMap (required (file lib f)) =
      (xs.filter fun j => tag (wire lib f) j == "Procedure").flatMap (pureQuery lib f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,select,ih,List.filter_cons]
    split <;> rfl

theorem exactList {lib f} (ok : admissible lib f) :
    requests (file lib f) = [.writes,.pureBody (o lib)] := by
  rw [requests,wireEq,restrict]
  change Query.writes :: (procs (wire lib f)).flatMap _ = _
  rw [ThorFamilyProcedures.owners,List.flatMap_cons]
  have first : pureQuery lib f (o lib) = [.pureBody (o lib)] := by
    rw [pureQuery,ThorFamilySelection.keyword]
    rfl
  rw [first]
  cases lib
  · have other : pureQuery false f (ThorFamilyProcedures.main f+2) = [] := by
      rw [pureQuery,mainKeyword ok]
      rfl
    simp only [Bool.false_eq_true,ite_false,List.flatMap_singleton,other,List.append_nil]
  · rfl

end ThorFamilyRequests

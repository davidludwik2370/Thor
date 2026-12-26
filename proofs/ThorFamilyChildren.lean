import ThorFamilyChain

/- Direct child order is computed across the whole file, not supplied
   to the arithmetic reader. In particular the executable's second
   procedure must not contribute a field or statement to the first. -/
namespace ThorFamilyChildren
open ThorFamilyRegistry
open ThorFamilyRows (header body rows binding)
open ThorFamilyLex (pivot next)
open ThorFamilyBody (close)
open ThorFamilyBindings (mainId)
open ThorFamilyReader (file)
open ThorFamilyChain (statements)
open ThorSyntaxPacking (owners)
open ThorScalar (Step Bytes File)
open ThorSemanticSites (children)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

theorem bodyChildren (xs : List Step) (p x i up n) (le : n ≤ up) (gt : up < i) :
    owners ((body p x xs i up).zipIdx i) n = if n = up then statements i xs else [] := by
  induction xs generalizing p x i with
  | nil =>
    by_cases same : n = up
    · subst n
      simp [body,owners,ThorFamilyRows.ident,Nat.ne_of_gt gt,statements]
    · simp [body,owners,ThorFamilyRows.ident,Ne.symm same,
        same,show i ≠ n by omega]
  | cons a as ih =>
    have len : (binding p x a i up).length = 5 := rfl
    rw [body,List.zipIdx_append,len,owners,List.filterMap_append]
    change owners ((binding p x a i up).zipIdx i) n ++
      owners ((body (next p x a) a.localName as (i+5) up).zipIdx (i+5)) n = _
    rw [ih _ _ _ (by omega)]
    have step : statements i (a::as) = i::statements (i+5) as := List.range'_succ
    have ne : i ≠ n := by omega
    have diff : i+2 ≠ n := by omega
    by_cases same : n = up
    · subst n; simp [binding,owners,ThorFamilyRows.ident,step,ne,diff]
    · simp [binding,owners,ThorFamilyRows.ident,same,Ne.symm same,ne,diff]

theorem endChildren (b i n) (gt : n < i) :
    owners ((ThorFamilyRows.entry b i).zipIdx i) n = if n = 0 then [i] else [] := by
  have ne : i ≠ n := by omega
  have ne2 : i+2 ≠ n := by omega
  have ne3 : i+3 ≠ n := by omega
  by_cases h : n = 0
  · subst n; simp [ThorFamilyRows.entry,owners,ThorFamilyRows.ident,ne]
  · simp [ThorFamilyRows.entry,owners,ThorFamilyRows.ident,h,Ne.symm h,ne,ne2,ne3]

theorem orderedChildren (lib f n) (le : n ≤ o lib+9) :
    children (file lib f) n =
      owners (header lib f).zipIdx n ++
      (if n = o lib+9 then statements (o lib+10) f.steps else []) ++
      (if lib then [] else if n = 0 then [mainId lib f] else []) := by
  have len : (header lib f).length = o lib+10 := by cases lib <;> rfl
  have suffix :
      owners ((if lib then [] else ThorFamilyRows.entry (close (pivot lib f) f.param f.steps)
        (15+f.steps.length*5)).zipIdx (mainId lib f)) n =
      (if lib then [] else if n = 0 then [mainId lib f] else []) := by
    cases lib
    · have eq : 15+f.steps.length*5 = mainId false f := by unfold mainId o; simp; omega
      rw [eq]
      exact endChildren _ _ _ (by unfold mainId; omega)
    · rfl
  change owners (rows lib f).zipIdx n = _
  have dec (x y z) : owners (x++y) z = owners x z ++ owners y z := List.filterMap_append
  simp only [rows,ThorFamilyPlan.derived,show (if lib then 5 else 3) = o lib from rfl,
    List.zipIdx_append,List.length_append,len,Nat.zero_add,ThorFamilyRows.count,dec]
  rw [bodyChildren _ _ _ _ _ _ le (by omega)]
  exact congrArg (fun r => _ ++ r) suffix

theorem allSites (lib f) :
    let u := file lib f
    let i := o lib
    children u 0 = 1::(if lib then [] else [mainId lib f]) ∧
    children u (i+2) = [i+3] ∧ children u (i+3) = [i+4,i+5] ∧
    children u (i+6) = [i+7] ∧ children u (i+7) = [i+8] ∧
    children u (i+9) = statements (i+10) f.steps := by
  dsimp only
  rw [orderedChildren _ _ _ (by omega),orderedChildren _ _ _ (by omega),
    orderedChildren _ _ _ (by omega),orderedChildren _ _ _ (by omega),
    orderedChildren _ _ _ (by omega),orderedChildren _ _ _ (by omega)]
  cases lib <;> simp only [o,ite_true,ite_false,Bool.false_eq_true,Nat.succ_ne_zero,List.append_nil] <;> repeat' constructor

end ThorFamilyChildren

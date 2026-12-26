import ThorParsedReview

/- An inductive specification without the search budget. Each normal
   branch contributes all of its exits, in source order. A branch that
   returns early never executes the remaining statements. -/
namespace ThorParsedExits
open ThorSemanticEffects
open ThorPermitFlow (Op Path)
open ThorSemanticSites (File)
open ThorParsedPermission (Decision)
open ThorParsedReview (lift)
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

inductive Expand : List Code → List Op → List Op → Plans → Plans → Prop where
  | endBlock : Expand [] xs ys cont (prefixOps xs cont)
  | act : Expand tail xs ys cont out →
      Expand (.now op :: tail) xs ys cont (prefixOps [op] out)
  | deferOp : Expand tail (op :: xs) ys cont out →
      Expand (.later op :: tail) xs ys cont out
  | own : Expand tail (clean.toList ++ xs) ys cont out →
      Expand (.acquire op clean :: tail) xs ys cont (prefixOps [op] out)
  | returnValue : Expand (.result s accessOp v :: tail) xs ys cont
      (prefixOps accessOp.toList [some (returned s v (xs ++ ys))])
  | returnStatus : Expand (.status s b :: tail) xs ys cont
      [some (before (xs ++ ys) (.leave s ⟨b,[],[]⟩))]
  | panic : Expand (.stop :: tail) xs ys cont [some (.stop [])]
  | block : Expand tail xs ys cont rest → Expand body [] (xs ++ ys) rest out →
      Expand (.seq body :: tail) xs ys cont out
  | arms : Expand tail xs ys cont rest → Expand [a] [] (xs ++ ys) rest left →
      Expand [b] [] (xs ++ ys) rest right →
      Expand (.branch a b :: tail) xs ys cont (left ++ right)

theorem exhaustive {fuel cs xs ys cont out}
    (found : paths fuel cs xs ys cont = some out) :
    Expand cs xs ys cont out := by
  induction fuel generalizing cs xs ys cont out with
  | zero => simp [paths] at found
  | succ fuel ih =>
    cases cs with
    | nil => cases found; exact .endBlock
    | cons c tail =>
      cases c with
      | branch a b =>
        obtain ⟨_,_,_,rest,l,r,rfl⟩ := alternatives found
        exact .arms (ih rest) (ih l) (ih r)
      | seq body =>
        obtain ⟨_,rest,b⟩ := Option.bind_eq_some_iff.mp found
        exact .block (ih rest) (ih b)
      | acquire op clean =>
        obtain ⟨_,rest,h⟩ := Option.bind_eq_some_iff.mp found
        cases h; exact .own (ih rest)
      | now op =>
        obtain ⟨_,rest,h⟩ := Option.bind_eq_some_iff.mp found
        cases h; exact .act (ih rest)
      | later op => exact .deferOp (ih found)
      | result => cases found; exact .returnValue
      | status => cases found; exact .returnStatus
      | stop => cases found; exact .panic

theorem exact {cs xs ys cont out} (run : Expand cs xs ys cont out) :
    ∃ fuel, ∀ n ≥ fuel, paths n cs xs ys cont = some out := by
  induction run with
  | endBlock | returnValue | returnStatus | panic =>
    exact ⟨1,by rintro (_|n) le; omega; rfl⟩
  | act _ ih | own _ ih | deferOp _ ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+1,?_⟩
    rintro (_|n) le
    · omega
    simp [paths,h n (by omega)]
  | block _ _ ih jh =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨l,j⟩ := jh
    refine ⟨max k l+1,?_⟩
    rintro (_|n) le
    · omega
    simp [paths,h n (by omega),j n (by omega)]
  | arms _ _ _ ih jh mh =>
    obtain ⟨k,h⟩ := ih
    obtain ⟨l,j⟩ := jh
    obtain ⟨m,z⟩ := mh
    refine ⟨max k (max l m)+1,?_⟩
    rintro (_|n) le
    · omega
    simp [paths,h n (by omega),j n (by omega),z n (by omega)]

theorem unique {cs xs ys cont a b} (l : Expand cs xs ys cont a) (r : Expand cs xs ys cont b) :
    a = b := by
  obtain ⟨k,h⟩ := exact l
  obtain ⟨n,u⟩ := exact r
  exact Option.some.inj ((h (max k n) (by omega)).symm.trans (u _ (by omega)))

theorem allPresent {ls : Plans} {res : List Path} (eq : ls.mapM id = some res) :
    ls = res.map some := by
  induction ls generalizing res with
  | nil => simp at eq; simp [eq]
  | cons x xs ih =>
    simp only [List.mapM_cons,Bind.bind,Option.bind_eq_some_iff,id_eq] at eq
    obtain ⟨y,rfl,ys,yes,endEq⟩ := eq
    cases endEq; simp [ih yes]

theorem body {f i ctx ps} (built : project f i = some (ctx,ps)) :
    ∃ owned code, ctx = context owned ∧ bodyCode f i owned = some code ∧ ps ≠ [] ∧
      ∀ out, Expand [code] [] [] [none] out ↔ out = ps.map some := by
  simp only [project,Bind.bind,Option.bind_eq_some_iff] at built
  obtain ⟨_,_,sig,_,rs,_,done⟩ := built
  split at done <;> try contradiction
  simp only [Option.bind_eq_some_iff] at done
  obtain ⟨_,_,_,_,code,got,ls,pathsOk,res,eq,_,ne,done⟩ := done
  cases done
  have eqList := allPresent eq
  have m := exhaustive pathsOk
  rw [eqList] at m
  refine ⟨_,code,rfl,got,?_,fun _ => ⟨fun q => unique q m,fun e => e.symm ▸ m⟩⟩
  intro nil
  simp [guard,nil] at ne
end ThorParsedExits

import ThorParsedBindings

/- Describe applicability without calling the overload planner. Keep
   argument permutation, substitutions and each individual conversion.
   A single maximum is required, including when results happen to agree. -/
namespace ThorParsedOverloads
open ThorFrontArguments ThorFrontInfer ThorFrontDispatch
open ThorFrontApply (dispatch)
open ThorFrontFiles (lookup active)
open ThorFrontCatalog (request)
set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

def Costs (env : Bindings) (xs : List (Ty × Ty)) (sum : Nat) :=
  ∃ costs : List Nat, xs.mapM (fun p => weight env p.1 p.2) = some costs ∧ costs.sum = sum

theorem conversions {env xs n} : total env xs = some n ↔ Costs env xs n := by
  induction xs generalizing n with
  | nil => simp [Costs,total]
  | cons p xs ih =>
    rcases p with ⟨x,y⟩
    simp only [total,bind,Option.bind_eq_some_iff,ih,Costs,List.mapM_cons]
    constructor
    · rintro ⟨a,ha,b,⟨cs,rel,rfl⟩,e⟩
      cases e
      exact ⟨a::cs,⟨a,ha,cs,rel,rfl⟩,by simp⟩
    · rintro ⟨cs,⟨a,ha,tail,rest,e⟩,rfl⟩
      cases e
      exact ⟨a,ha,tail.sum,⟨tail,rest,rfl⟩,by simp⟩

def Applies (s : Signature) (args : List Actual) (c : Choice) :=
  c.signature = s ∧ group s.params args = some c.groups ∧
  c.subst = bindings [] (pairs c.groups) ∧ Costs c.subst (pairs c.groups) c.score ∧
  output c.subst s = some c.result

theorem planning {s args c} : plan s args = some c ↔ Applies s args c := by
  simp only [plan,bind,Option.bind_eq_some_iff,Applies,← conversions]
  constructor
  · rintro ⟨b,g,n,w,r,o,e⟩; cases e; exact ⟨rfl,g,rfl,w,o⟩
  · rintro ⟨rfl,g,eq,w,o⟩
    refine ⟨_,g,c.score,?_,c.result,?_,?_⟩ <;> rw [← eq] <;> first | assumption | rfl

def Best (ss : List Signature) (args : List Actual) (c : Choice) :=
  (∃ s ∈ ss, Applies s args c) ∧
    ∀ s ∈ ss, ∀ other, Applies s args other → other.score ≤ c.score

theorem selected {ss args c} : c ∈ select ss args ↔ Best ss args c := by
  simp only [select,exactWinners,List.mem_filterMap,planning,Best]
  constructor
  · rintro ⟨h,no⟩; exact ⟨h,fun s m alt a => no alt ⟨s,m,a⟩⟩
  · rintro ⟨h,no⟩; exact ⟨h,fun alt ⟨s,m,a⟩ => no s m alt a⟩

theorem one {w d k call u} (ok : dispatch w d k call = some u) :
    let q := request w.catalog d call.qualifier call.name
    ∃ target, lookup w.catalog.flags q w.defs = some target ∧
      target.site = u.target ∧ active w.catalog.flags target.path ∧
      let ss := members w.catalog.flags w.defs target
      select ss call.args = [u.winner] ∧
      (∀ alt, Best ss call.args alt ↔ alt = u.winner) ∧
      Applies u.winner.signature call.args u.winner ∧
      substitute u.winner.subst u.winner.signature.result = some u.winner.result ∧
      u.winner.args.Perm call.args := by
  have h := ThorFrontApply.winner ok
  obtain ⟨_,t,_,look,site,act,_,_,_,_,_,_,perm,out,_⟩ := h
  have wins : select (members w.catalog.flags w.defs t) call.args = [u.winner] := by
    simp only [dispatch,look,bind,Option.bind_some] at ok
    split at ok
    · rename_i win found
      simp [guard,Option.bind_eq_some_iff] at ok
      obtain ⟨_,_,_,_,_,_,rfl⟩ := ok
      exact found
    · contradiction
  obtain ⟨s,_,ap⟩ := (selected.mp (show u.winner ∈ _ from wins.symm ▸
    (show u.winner ∈ [u.winner] from by simp))).1
  refine ⟨t,look,site,act,wins,?_,?_,out,perm⟩
  · intro alt; rw [← selected,wins,List.mem_singleton]
  · exact ap.1.symm ▸ ap

theorem tie {w d k call target x y}
    (look : lookup w.catalog.flags (request w.catalog d call.qualifier call.name) w.defs = some target)
    (a : Best (members w.catalog.flags w.defs target) call.args x)
    (b : Best (members w.catalog.flags w.defs target) call.args y)
    (ne : x ≠ y) : dispatch w d k call = none := by
  cases h : dispatch w d k call with
  | none => rfl
  | some u =>
    obtain ⟨t,eq,_,_,_,top,_⟩ := one h
    cases Option.some.inj (eq.symm.trans look)
    exact False.elim (ne (((top x).mp a).trans ((top y).mp b).symm))

end ThorParsedOverloads

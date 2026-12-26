import ThorStageDemand

/- Request discovery for a resolved region. A branch carries the result
   of resolving its guard. The guard's requests precede its alternatives.
   A runtime decision keeps explicit #run, never speculative execution.
   A quote is type-only and suppresses execution even of explicit sites. -/
namespace ThorStagePlan
open ThorStageDemand
variable {α : Type}

structure Job (α : Type) where
  facts : Facts
  arg : α
  deriving DecidableEq

inductive Plan (α : Type) where
  | skip
  | visit (x : Job α)
  | quote (t : Plan α)
  | seq (a b : Plan α)
  | branch (guard : Plan α) (value : Option Bool) (yes no : Plan α)

def required (x : Job α) := x.facts.explicitRun

-- Source demand is compositional. At an unresolved choice both arms
-- retain explicit requests in lexical order.
def demand : Plan α → List (Job α)
  | .skip | .quote _ => []
  | .visit x => [x]
  | .seq a b => demand a ++ demand b
  | .branch g v a b => demand g ++ match v with
    | some true => demand a
    | some false => demand b
    | none => (demand a ++ demand b).filter required

-- The lowering instead propagates a flag and builds a work list with a tail.
def discover : Plan α → Bool → List (Job α) → List (Job α)
  | .skip,_,k | .quote _,_,k => k
  | .visit x,forced,k => if forced && !x.facts.explicitRun then k else x::k
  | .seq a b,f,k => discover a f (discover b f k)
  | .branch g v a b,f,k =>
    discover g f (match v with
      | some t => if t then discover a f k else discover b f k
      | none => discover a true (discover b true k))

theorem order (p : Plan α) (f k) :
    discover p f k = (if f then (demand p).filter required else demand p) ++ k := by
  induction p generalizing f k with
  | skip | quote => simp [discover,demand]
  | visit x => cases f <;> cases h : x.facts.explicitRun <;> simp [discover,demand,required,h]
  | seq a b ha hb => cases f <;> simp [discover,demand,ha,hb]
  | branch g v a b hg ha hb =>
    rcases v with (_|_|_) <;> cases f <;>
      simp [discover,demand,hg,ha,hb,List.filter_filter]

theorem once (p : Plan α) : discover p false [] = demand p := by simp [order]

theorem guarded (p : Plan α) (x) (h : x ∈ discover p true []) : x.facts.explicitRun := by
  simpa [order,required] using (List.mem_filter.mp (show x ∈ (demand p).filter required by
    simpa [order] using h)).2

def lazy (g : Plan α) (isOr : Bool) (v : Option Bool) (right : Plan α) : Plan α :=
  .branch g (v.map (· != isOr)) right .skip

theorem skipped (g : Plan α) (b r f k) :
    discover (lazy g b (some b) r) f k = discover g f k := by
  simp [lazy,discover]

theorem active (g : Plan α) (b r f k) :
    discover (lazy g b (some (!b)) r) f k = discover g f (discover r f k) := by
  cases b <;> simp [lazy,discover]

-- Guard and first-match order for a switch. Each test can itself
-- contain requests or be a short-circuit alternative.
def alternatives (fallback : Plan α) : List (Plan α × Option Bool × Plan α) → Plan α
  | [] => fallback
  | (g,v,b)::xs => .branch g v b (alternatives fallback xs)

theorem chosen (d g b : Plan α) (xs f k) :
    discover (alternatives d ((g,some true,b)::xs)) f k =
    discover g f (discover b f k) := by simp [alternatives,discover]

theorem nested (g d a b : Plan α) :
    discover (.branch g none (.branch .skip (some false) d a) b) false [] =
    demand g ++ (demand a ++ demand b).filter required := by simp [once,demand]


-- An effectful operand may leave the guard's *truth* determined. A
-- failure still stops evaluation. A successful operand returns its state.
inductive Guard (σ : Type) where
  | literal (value : Bool)
  | effect (act : σ → Option (Bool × σ))
  | negate (condition : Guard σ)
  | logic (isOr : Bool) (left right : Guard σ)

def test : Guard σ → σ → Option (Bool × σ)
  | .literal b,s => some (b,s)
  | .effect f,s => f s
  | .negate g,s => (test g s).map fun (b,t) => (!b,t)
  | .logic stop x y,s => do
    let (v,t) ← test x s
    if v = stop then some (v,t) else test y t

def fixed : Guard σ → Option Bool
  | .literal b => some b
  | .effect _ => none
  | .negate g => (fixed g).map (!·)
  | .logic stop x y =>
    match fixed x with
    | some v => if v = stop then some v else fixed y
    | none => (fixed y).filter (· == stop)

theorem prediction {g : Guard σ} {b s v t}
    (determined : fixed g = some b) (done : test g s = some (v,t)) : v = b := by
  induction g generalizing b s v t with
  | literal a => simp [test] at done; simp [fixed] at determined; grind
  | effect f => simp [fixed] at determined
  | negate g ih =>
    cases e : test g s with
    | none => simp [test,e] at done
    | some p =>
      obtain ⟨x,r⟩ := p
      simp [test,e] at done
      cases h : fixed g with
      | none => simp [fixed,h] at determined
      | some a =>
        have hx := ih h e
        subst a
        cases x <;> simp [fixed,h] at determined done <;> grind
  | logic stop x y ix iy =>
    cases e : test x s with
    | none => simp [test,e] at done
    | some p =>
      obtain ⟨a,r⟩ := p
      simp only [test,e,Option.bind_eq_bind,Option.bind_some] at done
      cases h : fixed x with
      | some z =>
        have := ix h e
        subst z
        simp only [fixed,h] at determined
        by_cases halt : a = stop
        · simp [halt] at done determined; grind
        · exact iy (by simpa [halt] using determined) (by simpa [halt] using done)
      | none =>
        simp [fixed,h,Option.filter] at determined
        cases k : fixed y <;> simp [k] at determined
        by_cases halt : a = stop
        · simp [halt] at done; grind
        · exact (iy k (show test y r = some (v,t) by simpa [halt] using done)).trans determined.2

theorem fixedChoice {g : Guard σ} {b} (determined : fixed g = some b) (s : σ) (x y : Plan α) :
    (test g s).map (fun (v,t) => (t, demand (if v then x else y))) =
    (test g s).map (fun (_,t) => (t, discover (.branch .skip (fixed g) x y) false [])) := by
  cases e : test g s with
  | none => rfl
  | some pair =>
    obtain ⟨v,t⟩ := pair
    have eq := prediction determined e
    cases b <;> simp [eq,once,demand,determined]

end ThorStagePlan

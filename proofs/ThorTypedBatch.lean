import ThorTypedContexts

namespace ThorTyped
namespace Batch

-- A list of expression evaluations can escape before producing all its
-- values. A captured value is never a thunk pointing back at an operand.
def gather : List Action → State → Except Result (List Value) × State
  | [], s => (.ok [],s)
  | x::xs, s =>
    match x s with
    | ⟨.normal v,t⟩ => match gather xs t with
      | (.ok vs,u) => (.ok (v::vs),u)
      | (.error r,u) => (.error r,u)
    | ⟨r,t⟩ => (.error r,t)

def collect {α : Type} (xs : List Action) (abort : Result → State → α)
    (done : List Value → State → α) (s : State) : α :=
  match gather xs s with
  | (.ok vs,t) => done vs t
  | (.error r,t) => abort r t

-- The target initializes a private register then continues with the
-- remaining computations. There is no source list of results at runtime.
def save {α : Type} (abort : Result → State → α) :
    List Action → (List Value → State → α) → State → α
  | [], k, s => k [] s
  | x::xs, k, s => match x s with
    | ⟨.normal v,t⟩ => save abort xs (fun vs => k (v::vs)) t
    | ⟨r,t⟩ => abort r t

theorem once {α : Type} (abort : Result → State → α) (es : List Action)
    (k : List Value → State → α) : save abort es k = collect es abort k := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
    funext s
    simp only [save,collect,gather,ih]
    obtain ⟨r,t⟩ := e s
    cases r <;> try rfl
    simp only
    obtain ⟨out,_⟩ := gather es t
    cases out <;> rfl

def commit (p : Site) : List Value → List Value → Action
  | [], [] => pureValue .unit
  | d::ds, x::xs => bind (store p d x) fun _ => commit p ds xs
  | _,_ => bad

def parallel (p : Site) (ds xs : List Action) : Action :=
  collect ds Observation.mk fun ps => collect xs Observation.mk (commit p ps)

-- A mismatched arity is a static error. zip is used only after proving
-- that no destination or value can be truncated.
def writes (p : Site) : List (Value × Value) → Action
  | [] => pureValue .unit
  | (d,x)::rest => bind (store p d x) (fun _ => writes p rest)

def emit (p : Site) (ds xs : List Action) : Action :=
  save Observation.mk ds fun ps => save Observation.mk xs fun vs =>
    if ps.length = vs.length then writes p (ps.zip vs) else bad

theorem arity (es : List Action) (s t : State) (vs : List Value)
    (ok : gather es s = (.ok vs,t)) : vs.length = es.length := by
  induction es generalizing s vs with
  | nil => simp [gather] at ok; simp [← ok.1]
  | cons e es ih =>
    rw [gather] at ok
    cases hv : e s with
    | mk r u =>
      rw [hv] at ok
      cases r <;> simp at ok
      cases rest : gather es u with
      | mk out w =>
        rw [rest] at ok
        cases out with
        | error => simp at ok
        | ok ys =>
          simp at ok
          obtain ⟨rfl,rfl⟩ := ok
          simp [ih u ys rest]

theorem ordered (p : Site) (ds xs : List Value) (n : ds.length = xs.length) :
    writes p (ds.zip xs) = commit p ds xs := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp_all [writes,commit]
  | cons d ds ih =>
    cases xs with
    | nil => simp at n
    | cons x xs => simp [writes,commit,ih xs (Nat.succ.inj n)]

theorem simultaneous (p : Site) (ds xs : List Action) (n : ds.length = xs.length) :
    emit p ds xs = parallel p ds xs := by
  funext s
  simp only [emit,once,parallel,collect]
  cases hd : gather ds s with
  | mk ps t =>
    cases ps with
    | error => rfl
    | ok ps =>
      simp only
      cases hx : gather xs t with
      | mk vs u =>
        cases vs with
        | error => rfl
        | ok vs =>
          have same := (arity ds s t ps hd).trans (n.trans (arity xs t u vs hx).symm)
          simp [same,ordered p ps vs same]

theorem afterCapture (p : Site) (ds xs : List Action) (s t u : State) (ps vs : List Value)
    (left : gather ds s = (.ok ps,t)) (right : gather xs t = (.ok vs,u)) :
    parallel p ds xs s = commit p ps vs u := by
  simp [parallel,collect,left,right]

theorem cancelled (p : Site) (ds xs : List Action) (s t u : State) (ps : List Value) (r : Result)
    (left : gather ds s = (.ok ps,t)) (right : gather xs t = (.error r,u)) :
    parallel p ds xs s = ⟨r,u⟩ := by
  simp [parallel,collect,left,right]

-- Read back the exact cell, including any other alias of the same
-- generation. The update is relative to the current, not captured, array.
theorem visible (p : Site) (s : State) (root j k : Nat) (x : Int)
    (alive : s.memory.heap.alive root = true)
    (inside : j < (ThorSemantics.contents s.memory ⟨root,false⟩).length) :
    let t := store p (.cell root j) (.num x) s
    t.result = .normal .unit ∧ t.state.events = s.events ++ [.write root j x] ∧
    (ThorSemantics.contents t.state.memory ⟨root,false⟩)[k]? =
      if j = k then some x else (ThorSemantics.contents s.memory ⟨root,false⟩)[k]? := by
  simp only [store,alive,decide_eq_true inside,Bool.and_self,ite_true]
  by_cases eq : j = k
  · subst k
    simp [ThorSemantics.contents] at inside
    simp [ThorSemantics.contents,List.getElem?_set_self inside]
  · simp [ThorSemantics.contents,eq,List.getElem?_set_ne eq]

end Batch
end ThorTyped

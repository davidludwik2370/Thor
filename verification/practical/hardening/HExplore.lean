import HControl

namespace Practical.Hardening.Explore
open Practical.Hardening.Control
set_option autoImplicit false

abbrev Facts := Nat → Option Bool
def Fits (env : Env) (fs : Facts) := ∀ i b, fs i = some b → env i = b
def complete (fs : Facts) : Env := fun i => (fs i).getD false

theorem consistent (fs : Facts) : Fits (complete fs) fs := by
  intro i b h
  simp [complete,h]

def add (fs : Facts) (i : Nat) (b : Bool) : Facts :=
  fun j => if j = i then some b else fs j

-- A split on a stable predicate refines the context of both arms. A
-- repeated test in that path can only take the compatible arm.
def children (fs : Facts) : Turn → List (State × Facts)
  | .done _ => []
  | .go t => [(t,fs)]
  | .fork (.fixed b) l r => [(if b then l else r,fs)]
  | .fork .dynamic l r => [(l,fs),(r,fs)]
  | .fork (.input k p) l r =>
    match fs k with
    | some b => [(if b == p then l else r,fs)]
    | none => [(l,add fs k p),(r,add fs k (!p))]

theorem refinement {env fs k b} (absent : fs k = none) :
    Fits env (add fs k b) ↔ Fits env fs ∧ env k = b := by
  constructor
  · intro h
    refine ⟨?_, h k b (by simp [add])⟩
    intro i v known
    have ne : i ≠ k := by rintro rfl; simp [absent] at known
    exact h i v (by simp [add,ne,known])
  · rintro ⟨h,hk⟩ i v known
    by_cases same : i = k
    · subst i
      simpa [add,hk,eq_comm] using known
    · exact h i v (by simpa [add,same] using known)

def Contains {α : Type} (env : Env) (rows : List (α × Facts)) (v : α) :=
  ∃ fs, (v,fs) ∈ rows ∧ Fits env fs

theorem choices (s t : State) (fs : Facts) (env : Env) :
    Contains env (children fs (turn s)) t ↔ Fits env fs ∧ Step env s t := by
  unfold Contains Step
  cases turn s with
  | done => simp [children]
  | go => simp [children,and_comm]
  | fork g l r =>
    cases g with
    | fixed b => cases b <;> simp [children,permits,and_comm]
    | dynamic => simp [children,permits,or_and_right,exists_or,and_comm,and_or_left]
    | input k p =>
      cases eq : fs k with
      | some b =>
        by_cases ok : Fits env fs
        · have v := ok k b eq
          cases b <;> cases p <;> simp [children,eq,permits,v,ok,and_assoc]
        · simp [children,eq,ok,and_assoc]
      | none =>
        simp only [children,eq,List.mem_cons,List.not_mem_nil,or_false,
          Prod.mk.injEq,or_and_right,exists_or,and_assoc]
        simp only [exists_and_left,exists_eq_left,refinement eq]
        cases p <;> cases ek : env k <;> simp [permits,ek,and_comm]

-- None is a live frontier, never an empty exit list.
abbrev Row := Option Outcome × Facts
def survey : Nat → State → Facts → List Row
  | fuel, s, fs =>
    match turn s with
    | .done o => [(some o,fs)]
    | edge =>
      match fuel with
      | 0 => [(none,fs)]
      | n+1 => (children fs edge).flatMap fun child => survey n child.1 child.2

theorem enabled (env : Env) {s : State} (live : ∀ o, turn s ≠ .done o) :
    ∃ t, Step env s t := by
  unfold Step
  cases h : turn s with
  | done o => exact False.elim (live o h)
  | go t => exact ⟨t,rfl⟩
  | fork g l r =>
    suffices permits env g true ∨ permits env g false from this.elim
      (fun h => ⟨l,Or.inl ⟨h,rfl⟩⟩) (fun h => ⟨r,Or.inr ⟨h,rfl⟩⟩)
    cases g with
    | fixed b => cases b <;> simp [permits]
    | dynamic => simp [permits]
    | input k p => cases p <;> cases e : env k <;> simp [permits,e]

theorem advance (env : Env) (n : Nat) (s : State) (fs : Facts) (o : Option Outcome)
    (live : ∀ x, turn s ≠ .done x) :
    Contains env (survey (n+1) s fs) o ↔
      ∃ t facts, (t,facts) ∈ children fs (turn s) ∧ Contains env (survey n t facts) o := by
  have step : survey (n+1) s fs =
      (children fs (turn s)).flatMap fun p => survey n p.1 p.2 := by
    rw [survey]
    cases h : turn s with
    | done x => exact False.elim (live x h)
    | _ => rfl
  rw [step]
  constructor
  · rintro ⟨ctx,mem,ok⟩
    obtain ⟨⟨t,facts⟩,child,row⟩ := List.mem_flatMap.mp mem
    exact ⟨t,facts,child,ctx,row,ok⟩
  · rintro ⟨t,facts,child,ctx,row,ok⟩
    exact ⟨ctx,List.mem_flatMap.mpr ⟨(t,facts),child,row⟩,ok⟩


-- The concrete semantics has no search bound. Within only counts how
-- many transitions its derivation used, independently of the work list.
def Within (env : Env) : Nat → State → Outcome → Prop
  | 0, s, o => turn s = .done o
  | n+1, s, o => turn s = .done o ∨ ∃ t, Step env s t ∧ Within env n t o

def Real (env : Env) (n : Nat) (s : State) : Option Outcome → Prop
  | none => Beyond env n s
  | some o => Within env n s o

theorem terminal {s o} (eq : turn s = .done o) (env : Env) (n : Nat) (v : Option Outcome) :
    Real env n s v ↔ v = some o := by
  cases v <;> cases n <;> simp [Real,Beyond,Within,Step,eq,eq_comm]

theorem exactRows (env : Env) (n : Nat) (s : State) (fs : Facts) (v : Option Outcome) :
    Contains env (survey n s fs) v ↔ Fits env fs ∧ Real env n s v := by
  induction n generalizing s fs with
  | zero =>
    by_cases halted : ∃ x, turn s = .done x
    · obtain ⟨o,h⟩ := halted
      rw [terminal h]
      simp [Contains,survey,h,and_comm]
    · have live := not_exists.mp halted
      cases v with
      | some o =>
        cases h : turn s with
        | done x => exact False.elim (live x h)
        | _ => simp [Contains,survey,h,Real,Within]
      | none =>
        have edge : Real env 0 s none := enabled env live
        cases h : turn s with
        | done x => exact False.elim (live x h)
        | _ => simp [Contains,survey,h,edge]
  | succ n ih =>
    by_cases halted : ∃ x, turn s = .done x
    · obtain ⟨o,h⟩ := halted
      rw [terminal h]
      simp [Contains,survey,h,and_comm]
    · have live := not_exists.mp halted
      have step : Real env (n+1) s v ↔ ∃ t, Step env s t ∧ Real env n t v := by
        cases v <;> simp [Real,Within,Beyond,live]
      rw [advance env n s fs v live,step]
      constructor
      · rintro ⟨t,facts,child,row⟩
        obtain ⟨ok,rest⟩ := (ih t facts).mp row
        obtain ⟨first,edge⟩ := (choices s t fs env).mp ⟨facts,child,ok⟩
        exact ⟨first,t,edge,rest⟩
      · rintro ⟨first,t,edge,rest⟩
        obtain ⟨facts,child,ok⟩ := (choices s t fs env).mpr ⟨first,edge⟩
        exact ⟨t,facts,child,(ih t facts).mpr ⟨ok,rest⟩⟩

theorem withinDone {env n s o} (h : Within env n s o) : Finishes env s o := by
  induction n generalizing s with
  | zero => exact .endAt h
  | succ n ih =>
    rcases h with done | ⟨t,edge,rest⟩
    · exact .endAt done
    · exact .more edge (ih rest)

theorem withinOrCut {env s o} (run : Finishes env s o) (n : Nat) :
    Within env n s o ∨ Beyond env n s := by
  induction run generalizing n with
  | endAt h => cases n <;> simp [Within,h]
  | @more s t o step _ ih =>
    cases n with
    | zero => exact .inr ⟨t,step⟩
    | succ n =>
      rcases ih n with rest|cut
      · exact .inl (.inr ⟨t,step,rest⟩)
      · exact .inr ⟨t,step,cut⟩

def rows (n : Nat) (s : State) := (survey n s (fun _ => none)).map Prod.fst

theorem represented {n s v} : v ∈ rows n s ↔ ∃ env, Real env n s v := by
  constructor
  · intro mem
    obtain ⟨⟨v,fs⟩,row,rfl⟩ := List.mem_map.mp mem
    exact ⟨complete fs,((exactRows _ _ _ _ _).mp ⟨fs,row,consistent fs⟩).2⟩
  · rintro ⟨env,h⟩
    obtain ⟨fs,row,_⟩ := (exactRows env n s (fun _ => none) v).mpr
      ⟨by simp [Fits],h⟩
    exact List.mem_map.mpr ⟨(v,fs),row,rfl⟩

theorem frontier {n s} : none ∈ rows n s ↔ ∃ env, Beyond env n s :=
  represented

theorem completePaths {n s} (closed : none ∉ rows n s) (o : Outcome) :
    some o ∈ rows n s ↔ ∃ env, Finishes env s o := by
  constructor
  · intro mem
    obtain ⟨env,h⟩ := represented.mp mem
    exact ⟨env,withinDone h⟩
  · rintro ⟨env,run⟩
    rcases withinOrCut run n with h|h
    · exact represented.mpr ⟨env,h⟩
    · exact False.elim (closed (frontier.mpr ⟨env,h⟩))

end Practical.Hardening.Explore

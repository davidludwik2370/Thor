import P3Control

namespace Production
open PartC
set_option autoImplicit false

-- Every accepted entry has an initial world and a continuation. Internal
-- calls may be recursive. The caller need not provide an execution.
structure EntryPoint where
  initial : Heap
  body : Eval.Code

structure Program where
  abi : Public
  procedures : Eval.Table
  enter : Context → Option EntryPoint
  -- A required choice is an obligation even for a nondeterministic program.
  requiredChoices : Context → Observation → Prop
  hostEffects : List Effect → Prop

def Program.accepts (p : Program) (i : Context) := ∃ e, p.enter i = some e

def Program.behavior (p : Program) (i : Context) (o : Observation) :=
  ∃ e, p.enter i = some e ∧
    Observed (Eval.motion p.procedures) ⟨e.initial,e.body,[]⟩ o

-- States can always step. Exhibit one maximal run without a fairness
-- assumption for local evaluation. Worker scheduling must implement the
-- external policy separately, inside the choice of allowed transitions.
namespace Path

abbrev Configuration := Eval.State
abbrev Next := Configuration → Tick Configuration

def iterate (next : Next) (start : Configuration) : Nat → Configuration
  | 0 => start
  | n+1 =>
    match next (iterate next start n) with
    | .advance _ q' => q'
    | .halt _ _ => iterate next start n

theorem prefixOf {m : Dynamics Configuration} (next : Next) (ok : ∀ q, m q (next q))
    (q : Configuration) (n : Nat) : ∃ es, Steps m q es (iterate next q n) := by
  induction n with
  | zero => exact ⟨[],.nil _⟩
  | succ n ih =>
    obtain ⟨es,h⟩ := ih
    rw [iterate]
    cases a : next (iterate next q n) with
    | halt => exact ⟨es,h⟩
    | advance e r =>
      have s := ok (iterate next q n)
      rw [a] at s
      exact ⟨_,stepsTrans h (.cons s (.nil _))⟩

-- From any state we can either reach a final result or reach one
-- visible event or step silently forever.
theorem separate {m : Dynamics Configuration} (next : Next) (ok : ∀ q, m q (next q))
    (q : Configuration) :
    (∃ r why s, Steps m q [] r ∧ m r (.halt why s)) ∨
    (∃ e r, Steps m q [e] r) ∨ Silent m q := by
  by_cases outcome : ∃ r why s, Steps m q [] r ∧ m r (.halt why s)
  · exact .inl outcome
  by_cases event : ∃ e r, Steps m q [e] r
  · exact .inr (.inl event)
  have advance (r) (h : Steps m q [] r) : ∃ t, next r = .advance none t := by
    have s := ok r
    cases eq : next r with
    | halt y w =>
      rw [eq] at s
      exact (outcome ⟨r,y,w,h,s⟩).elim
    | advance o t =>
      cases o with
      | some e =>
        rw [eq] at s
        exact (event ⟨e,t,stepsTrans h (.cons s (.nil _))⟩).elim
      | none => exact ⟨t,rfl⟩
  have reach : ∀ n, Steps m q [] (iterate next q n) := by
    intro n
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      obtain ⟨_,eq⟩ := advance _ ih
      have k := ok (iterate next q n)
      rw [eq] at k
      rw [iterate,eq]
      exact stepsTrans ih (.cons k (.nil _))
  refine .inr (.inr ⟨iterate next q,rfl,fun i => ?_⟩)
  obtain ⟨_,eq⟩ := advance _ (reach i)
  have h := ok (iterate next q i)
  rw [iterate,eq]
  rwa [eq] at h

theorem progress {m : Dynamics Configuration} (next : Next) (ok : ∀ q, m q (next q))
    (q : Configuration) : ∃ o, Observed m q o := by
  classical
  by_cases finite : ∃ es r why s, Steps m q es r ∧ m r (.halt why s)
  · obtain ⟨es,r,w,s,h,k⟩ := finite
    exact ⟨.finite es w s,r,h,k⟩
  by_cases quiet : ∃ es r, Steps m q es r ∧ Silent m r
  · obtain ⟨es,r,h,k⟩ := quiet
    exact ⟨.silent es,r,h,k⟩
  let Reach := { r // ∃ es, Steps m q es r }
  have advances : ∀ r : Reach, ∃ p : Effect × Reach, Steps m r.val [p.1] p.2.val := by
    rintro ⟨r,es,h⟩
    rcases separate next ok r with ⟨t,w,s,l,k⟩ | ⟨e,t,l⟩ | quiet'
    · exact (finite ⟨_,t,w,s,stepsTrans h l,k⟩).elim
    · exact ⟨(e,⟨t,_,stepsTrans h l⟩),l⟩
    · exact (quiet ⟨es,r,h,quiet'⟩).elim
  let pick (r : Reach) := Classical.choose (advances r)
  let run := Nat.rec (motive := fun _ => Reach) ⟨q,[],.nil _⟩ (fun _ r => (pick r).2)
  exact ⟨.infinite (fun n => (pick (run n)).1),fun n => (run n).val,rfl,
    fun i => Classical.choose_spec (advances (run i))⟩

end Path

theorem acceptedRuns (p : Program) (i : Context) (h : p.accepts i) :
    ∃ o, p.behavior i o := by
  obtain ⟨e,ok⟩ := h
  obtain ⟨o,s⟩ := Path.progress (m := Eval.motion p.procedures)
      (Eval.tick p.procedures 0) (fun _ => ⟨0,rfl⟩) ⟨e.initial,e.body,[]⟩
  exact ⟨o,e,ok,s⟩

-- Every source error is tied to a failed judgment, in source coordinates.
-- An implementation can use its own wording. Empty streams, unrelated
-- diagnostics and reordering causes are not accepted.
structure Cause where
  phase : String
  rule : String
  location : Site
  related : List Site
  deriving DecidableEq

def cause (n : Notice) : Cause := ⟨n.phase,n.rule,n.primary,n.related⟩

inductive Reading where
  | accepts (program : Program)
  | rejects (first : Cause) (more : List Cause)
  | outside

abbrev ReadingOf (X : Type) := Platform → X → Reading

def Reading.accepted : Reading → Prop
  | .accepts _ => True
  | _ => False

def Reading.errors : Reading → List Cause
  | .rejects first rest => first::rest
  | _ => []

def Reading.public : Reading → Public
  | .accepts prog => prog.abi
  | _ => ⟨[],[],[],[]⟩

def Reading.allows (r : Reading) (k : Program → Prop) :=
  ∃ p, r = .accepts p ∧ k p

def meaning {X : Type} (read : ReadingOf X) (files : Platform → X → Tree) : Language X where
  valid p x := (read p x).accepted
  api p x := (read p x).public
  permits p x i := (read p x).allows fun prog => prog.accepts i
  observes p x i o := (read p x).allows fun prog => prog.behavior i o
  required p x i o := (read p x).allows fun prog => prog.requiredChoices i o
  host p x h := (read p x).allows fun prog => prog.hostEffects h
  rejects p x := (read p x).errors ≠ []
  diagnoses p x ds := reported (files p x) ds ∧ ds.map cause = (read p x).errors

def appropriate {X : Type} (read : ReadingOf X) (p : Platform) (x : X) (n : Notice) :=
  cause n ∈ (read p x).errors

theorem refusesOnly {X : Type} (read : ReadingOf X) (files : Platform → X → Tree)
    (p x) : (meaning read files).valid p x → ¬(meaning read files).rejects p x := by
  change (read p x).accepted → ¬(read p x).errors ≠ []
  cases read p x <;> simp [Reading.accepted,Reading.errors]

theorem rejectionReport {X : Type} (read : ReadingOf X) (files : Platform → X → Tree)
    (p x ds) (ok : (meaning read files).diagnoses p x ds) (nonempty : ds ≠ []) :
    reported (files p x) ds ∧ ∃ n ∈ ds, appropriate read p x n := by
  obtain ⟨sites,causes⟩ := ok
  cases ds with
  | nil => contradiction
  | cons hd tl =>
    refine ⟨sites,hd,List.mem_cons_self,?_⟩
    unfold appropriate
    rw [← causes]
    exact List.mem_cons_self

-- Invalid Odin and absent target readings are never an acceptable
-- translation. The last stage cannot defer a mandatory error to a
-- fabricated source rejection by the target language.
def deliveredProgram (parse : Platform → Target → Option Program) (p : Platform)
    (t : Target) : Reading :=
  match parse p t with
  | none => .outside
  | some prog =>
    .accepts { prog with hostEffects := fun h => h = t.hostTrace
                         requiredChoices := prog.behavior }

def output (parse : Platform → Target → Option Program) : Language Target :=
  meaning (deliveredProgram parse) (fun _ t => t.files)

theorem outputFinal (parse : Platform → Target → Option Program) : FinalLanguage (output parse) := by
  simp only [output, meaning]
  refine ⟨?_,?_,?_,?_⟩
  · intro p t
    unfold deliveredProgram
    cases k : parse p t <;> simp [k,Reading.errors]
  · intro p t ok
    unfold deliveredProgram at ok ⊢
    cases k : parse p t with
    | none => simp [k,Reading.accepted] at ok
    | some prog => simp only [k]; exact ⟨{ prog with hostEffects := fun h => h = t.hostTrace, requiredChoices := prog.behavior },rfl,rfl⟩
  · rintro p t i _ ⟨prog,eq,h⟩
    obtain ⟨o,k⟩ := acceptedRuns prog i h
    exact ⟨o,prog,eq,k⟩
  · rintro p t i o _ _ ⟨prog,eq,h⟩
    refine ⟨prog,eq,?_⟩
    unfold deliveredProgram at eq
    split at eq <;> cases eq
    exact h

end Production

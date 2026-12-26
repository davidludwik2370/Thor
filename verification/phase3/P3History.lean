import PhaseTwo

/- A complete observation needs one coherent run. Having a different
   terminating run for every finite prefix is not evidence of divergence. -/
namespace Production
open PartC
set_option autoImplicit false

inductive Tick (S : Type) where
  | advance (out : Option Effect) (next : S)
  | halt (reason : Stop) (visible : Shared)

abbrev Dynamics (S : Type) := S → Tick S → Prop

variable {S : Type} {m : Dynamics S}

inductive Steps (m : Dynamics S) : S → List Effect → S → Prop where
  | nil (q) : Steps m q [] q
  | cons {q r s out es} : m q (.advance out r) → Steps m r es s →
      Steps m q (out.toList ++ es) s

theorem stepsTrans {q r s : S} {xs ys : List Effect}
    (first : Steps m q xs r) (second : Steps m r ys s) : Steps m q (xs ++ ys) s := by
  induction first with
  | nil => exact second
  | cons h _ ih => rw [List.append_assoc]; exact .cons h (ih second)

-- Silent steps may occur between consecutive effects, with no uniform
-- bound. The witnessed run cannot end, get stuck or skip any effects.
def Silent (m : Dynamics S) (q : S) :=
  ∃ run : Nat → S, run 0 = q ∧ ∀ i, m (run i) (.advance none (run (i+1)))

def Productive (m : Dynamics S) (q : S) (out : Nat → Effect) :=
  ∃ run : Nat → S, run 0 = q ∧ ∀ i, Steps m (run i) [out i] (run (i+1))

def Observed (m : Dynamics S) (q : S) : Observation → Prop
  | .finite es why state => ∃ r, Steps m q es r ∧ m r (.halt why state)
  | .silent es => ∃ r, Steps m q es r ∧ Silent m r
  | .infinite out => Productive m q out

theorem coherentPrefixes {q : S} {out : Nat → Effect} (h : Productive m q out) :
    ∃ run : Nat → S, ∀ n, Steps m q ((List.range n).map out) (run n) := by
  obtain ⟨run,hzero,step⟩ := h
  refine ⟨run, fun n => ?_⟩
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, hzero]; exact .nil _
  | succ n ih =>
      rw [List.range_succ,List.map_append]
      exact stepsTrans ih (step n)

def Deterministic (m : Dynamics S) := ∀ q x y, m q x → m q y → x = y

theorem silentStep {q : S} (d : Deterministic m) (h : Silent m q) {t} (k : m q t) :
    ∃ r, t = .advance none r ∧ Silent m r := by
  obtain ⟨f,hf,h⟩ := h
  subst q
  exact ⟨f 1,d _ _ _ k (h 0),fun i => f (i+1),rfl,fun i => h (i+1)⟩

theorem silentSuffix {q r : S} {es} (d : Deterministic m)
    (h : Silent m q) (s : Steps m q es r) : es = [] ∧ Silent m r := by
  induction s with
  | nil => exact ⟨rfl,h⟩
  | cons k _ ih =>
    obtain ⟨_,eq,more⟩ := silentStep d h k
    cases eq
    exact ih more

theorem silentOnly {q : S} (d : Deterministic m) (h : Silent m q) (o : Observation) :
    Observed m q o ↔ o = .silent [] := by
  constructor
  · cases o with
    | finite es why state =>
      rintro ⟨_,s,k⟩
      obtain ⟨_,eq,_⟩ := silentStep d (silentSuffix d h s).2 k
      cases eq
    | silent es =>
      rintro ⟨_,s,_⟩
      rw [(silentSuffix d h s).1]
    | infinite out =>
      rintro ⟨f,hf,step⟩
      subst q
      cases (silentSuffix d h (step 0)).1
  · rintro rfl
    exact ⟨q,.nil _,h⟩

theorem stuck {q : S} (blocked : ∀ t, ¬ m q t) (o : Observation) : ¬ Observed m q o := by
  have stop : ∀ es r, Steps m q es r → es = [] ∧ q = r := by
    intro es r h
    cases h with
    | nil => exact ⟨rfl,rfl⟩
    | cons k _ => exact (blocked _ k).elim
  cases o with
  | finite es why state =>
    rintro ⟨_,s,k⟩
    cases (stop _ _ s).2
    exact blocked _ k
  | silent es =>
    rintro ⟨_,s,f,hf,step⟩
    exact blocked _ ((hf.trans (stop _ _ s).2.symm) ▸ step 0 :
      m q (.advance none (f 1)))
  | infinite out =>
    rintro ⟨f,hf,step⟩
    have k := step 0
    rw [hf] at k
    cases (stop _ _ k).1

end Production

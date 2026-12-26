import P3HostBridge
import P3SameProject

/- One distribution of the reference obligations over the completed
   project reader. Derive domain, settings and classification from the
   same plan pair. In particular a correct answer paired with a different
   request, a failed read, or an unrelated divergent job is insufficient. -/
namespace Production.Standard.Flow.Bridge
open PartC
open ThorShipReads (run)
open Physical (effective)
set_option autoImplicit false

variable {s : Origins.Specification} {p : Platform} {x : Input}
variable {i : Origins.Prepared} {more : Source}

def selected (more : Source) (p : Platform) (i : Origins.Prepared) :=
  Blocks.extend (Calls.extend (Packages.extend (Workers.extend (Numbers.extend more)))) p (Reviewed.canonical i)

-- Scalar entries have a direct specification, without a Flow runtime.
-- An early failure must already be an exact denial in the selected
-- reference. Neither case can assume a compiler disposition.
inductive Pair (w : ThorShipReads.World) (more : Source) (p : Platform) (i : Origins.Prepared) :
    Host.Plan → Prop where
  | scalar {file h} :
      Reference.readFile p (Reviewed.canonical i) = some file →
      describes (Reference.scalar file) (Host.Runtime.program h []) →
      Pair w more p i (.ready h)
  | general {h} :
      Reference.readFile p (Reviewed.canonical i) = none →
      Related w (selected more p i) h → Pair w more p i h

theorem pair {w h} (ok : Pair w more p i h) :
    Agrees (Reviewed.decideSource more p w (Reviewed.canonical i))
      (run w (Host.schedule [] h)) := by
  cases ok with
  | scalar isFile same =>
    rw [Reviewed.decideSource,isFile]
    exact same
  | general misses linked =>
    rw [Reviewed.decideSource,misses]
    exact matched linked []

-- The previous search can be run with any larger witness bound.
-- An incomplete view and a finished tree cannot both be obtained.
theorem stable {w n m view other}
    (l : run w (Syntax.read p i n) = some view)
    (r : run w (Syntax.read p i m) = some other) : view = other := by
  rw [← ThorShipReads.agreement] at l r
  obtain ⟨⟨a,u⟩,left,rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨⟨b,v⟩,right,rfl⟩ := Option.map_eq_some_iff.mp r
  have first := Syntax.grows p i n (max n m) (Nat.le_max_left _ _) w _ left
  have second := Syntax.grows p i m (max n m) (Nat.le_max_right _ _) w _ right
  exact congrArg Prod.fst (Option.some.inj (first.symm.trans second))

inductive Path (s : Origins.Specification) (more : Source) (p : Platform)
    (x : Input) (i : Origins.Prepared) : Prop where
  | checked {ts ps} : Syntax.Project p x ts → Locals.pages ts = some ps →
      Pair (effective x) more p i (s.laws.start p i ps) → Path s more p x i
  | early {n view c cs} :
      run (effective x) (Syntax.read p i n) = some view →
      (∀ ts, view ≠ .complete ts) →
      run (effective x) (s.thor p i view) = some (.rejects c cs) →
      Reviewed.decideSource more p (effective x) (Reviewed.canonical i) =
        some (.invalid c cs) → Path s more p x i

abbrev starts (s : Origins.Specification) (p : Platform) (x : Input) (i : Origins.Prepared) :=
  Scope.Entry s.equipment p x i

def Delivery (s : Origins.Specification) (p : Platform) (x : Input)
    (i : Origins.Prepared) (d : Decision) :=
  s.resources p x ∧ Origins.configuration s.thor p x = some (i.settings p) ∧
    Outcome d (Origins.classify s.thor p x)

theorem deliver (entry : starts s p x i) {n view r d}
    (read : run (effective x) (Syntax.read p i n) = some view)
    (found : run (effective x) (s.thor p i view) = some r)
    (out : Outcome d r) : Delivery s p x i d := by
  have obs : run (effective x) (Origins.job s.thor p (Origins.request x) n) =
      some (i.settings p,r) := by
    rw [Origins.job,ThorShipReads.chain,entry.1,Option.bind_some,ThorShipReads.chain,read,
      Option.bind_some,ThorShipReads.chain,found]
    rfl
  rw [← ThorShipReads.agreement] at obs
  obtain ⟨⟨answer,log⟩,raw,eq⟩ := Option.map_eq_some_iff.mp obs
  change answer = (i.settings p,r) at eq
  subst answer
  have observation : Origins.observe s.thor p x = some ((i.settings p,r),log) :=
    Origins.finite.mpr ⟨n,raw⟩
  refine ⟨⟨i,entry,?_⟩,by simp [Origins.configuration,observation],by simpa [Origins.classify,observation]⟩
  rintro ⟨ts,ps,parsed,built,infinite⟩
  obtain ⟨m,produced⟩ := Syntax.completed parsed entry.1
  cases stable read produced
  simp only [Origins.Specification.thor,Locals.judge,built] at found
  have reached := Host.returns.mp found
  rw [Host.infinite.mpr infinite] at reached
  cases reached

theorem noEntry (entry : starts s p x i) {ts ps}
    (parsed : Syntax.Project p x ts) (built : Locals.pages ts = some ps)
    (cycles : Host.Diverges (effective x) (s.laws.start p i ps)) :
    ¬s.resources p x := by
  rintro ⟨j,other,finite⟩
  cases Option.some.inj (other.1.symm.trans entry.1)
  exact finite ⟨ts,ps,parsed,built,cycles⟩

theorem result (entry : starts s p x i) (path : Path s more p x i) :
    match Reviewed.decideSource more p (effective x) (Reviewed.canonical i) with
    | none => ¬ s.resources p x
    | some d => Delivery s p x i d := by
  cases path with
  | early read _ found denied =>
    rw [denied]
    exact deliver entry read found ⟨rfl,rfl⟩
  | @checked ts ps parsed built related =>
    obtain ⟨n,observed⟩ := Syntax.completed parsed entry.1
    have eq := pair related
    cases code : Reviewed.decideSource more p (effective x) (Reviewed.canonical i) <;>
      rw [code] at eq <;> cases sched : run (effective x) (Host.schedule [] (s.laws.start p i ps)) with
    | none => rw [sched] at eq; contradiction
    | some value =>
      rw [sched] at eq
      cases value with
      | none => first | exact noEntry entry parsed built (Host.infinite.mp sched) | cases eq
      | some answer =>
        have seen : run (effective x) (s.thor p i (.complete ts)) = some answer := by
          simp only [Origins.Specification.thor,Locals.judge,built]
          exact Host.returns.mpr sched
        first | exact deliver entry observed seen eq | cases eq

def Coverage (s : Origins.Specification) (more : Source) :=
  ∀ p x i, starts s p x i → Path s more p x i

theorem complete (covers : Coverage s more) {opt d}
    (observed : Reviewed.standard s.equipment more p x = some (opt,d)) :
    s.resources p x ∧ Origins.configuration s.thor p x = some opt ∧
      Outcome d (Origins.classify s.thor p x) := by
  obtain ⟨i,e,_⟩ := Reviewed.domain.mp (show (Reviewed.standard s.equipment more p x).isSome by
    rw [observed]; rfl)
  rw [Reviewed.atEntry e] at observed
  have done := result e (covers _ _ _ e)
  obtain ⟨z,h,eq⟩ := Option.map_eq_some_iff.mp observed
  rw [h] at done
  cases eq
  exact done

theorem adequate (covers : Coverage s more)
    (leaf : Literal.Rule (Reviewed.standard s.equipment more) s.equipment) :
    Adequate (Reviewed.standard s.equipment more) s where
  literals := leaf
  domain := by
    intro platform x
    constructor
    · intro supported
      obtain ⟨i,e,ends⟩ := supported
      have done := result e (covers _ _ _ e)
      rw [Reviewed.atEntry e]
      cases h : Reviewed.decideSource more platform (effective x) (Reviewed.canonical i) with
      | some => rfl
      | none =>
        rw [h] at done
        exact (done ⟨i,e,ends⟩).elim
    · intro h
      obtain ⟨⟨opt,d⟩,ok⟩ := Option.isSome_iff_exists.mp h
      exact (complete covers ok).1
  settings := fun _ _ _ _ ok => (complete covers ok).2.1
  valid := by
    intro platform x opt b ok
    have describes := (complete covers ok).2.2
    cases e : Origins.classify s.thor platform x <;> rw [e] at describes
    · exact ⟨_,rfl,describes⟩
    all_goals contradiction
  invalid := by
    intro platform x opt c cs ok
    have eq := (complete covers ok).2.2
    cases e : Origins.classify s.thor platform x <;> rw [e] at eq <;> try contradiction
    rw [eq.1,eq.2]

-- This is a sufficient alternative to filling the four source
-- correspondence fields independently. Only the literal minimum is
-- separate. The production and command obligations are unchanged.
theorem bySteps {t : Tools} {laws : Locals.Rules}
    (covers : Coverage (t.spec laws) more)
    (leaf : Literal.Rule (Reviewed.standard t.equipment more) t.equipment)
    (implementation : Work.Realizes (t.spec laws) t.processor)
    (commands : CommandLaws (Reviewed.standard t.equipment more) t) :
    Correct (Reviewed.standard t.equipment more) t :=
  discharge ⟨laws,adequate covers leaf,implementation,commands⟩

end Production.Standard.Flow.Bridge

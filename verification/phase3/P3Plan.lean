import P3Discovery

/- The reference consumes the prepared source tree, never compiler
   output. Physical support, flags, overlays, evaluation of demanded
   host jobs, observations and memory verdicts are fixed here. -/
namespace Production.Standard.Flow
open PartC
set_option autoImplicit false

structure Runtime where
  machine : Machine
  abi : Public
  required : Context → Observation → Prop

-- No 'unsupported', 'outside', fuel, user-supplied settings, safety
-- verdict, observation set, or separate access simulation. A negative
-- lookup and an unavailable reply are different inputs to 'ask'.
inductive Plan where
  | accept (runtime : Runtime)
  | reject (first : Cause) (others : List Cause)
  | ask (q : ThorShipReads.Query) (next : Option ThorShipReads.Value → Plan)
  | graph (root : Physical.Request) (edges : Physical.Imports)
      (next : Option Physical.Walk → Plan)
  | demand (mode : Host.Demand) (whereAt : Site) (job : Host.Process)
      (next : List Value → Shared → Plan)

abbrev Source := Platform → Origins.Prepared → Plan

def runtime (r : Runtime) (es : List Effect) :=
  behavior r.machine r.abi r.required es

abbrev jobCause := Host.jobCause

def badJob (whereAt : Site) (outcome : Stop) : Decision :=
  .invalid (jobCause whereAt outcome) []

noncomputable def resolve (w : ThorShipReads.World) (es : List Effect) : Plan → Option Decision
  | .accept r => some (.valid (runtime r es))
  | .reject c cs => some (.invalid c cs)
  | .ask q rest => resolve w es (rest (w q))
  | .graph root edges rest => resolve w es (rest (Discovery.discover w edges root))
  | .demand mode site job rest =>
    match Host.Process.result job with
    | none => none
    | some z =>
      match Host.answer mode z.reason with
      | none => some (badJob site z.reason)
      | some vs => resolve w (es ++ z.effects) (rest vs z.final)

inductive Infinite (w : ThorShipReads.World) : Plan → Prop where
  | asked {q k} : Infinite w (k (w q)) → Infinite w (.ask q k)
  | walked {root edges k} : Infinite w (k (Discovery.discover w edges root)) → Infinite w (.graph root edges k)
  | running {mode site job k} : Host.Process.Continues job → Infinite w (.demand mode site job k)
  | answered {mode site job k z vs} : Host.Process.result job = some z →
      Host.answer mode z.reason = some vs →
      Infinite w (k vs z.final) → Infinite w (.demand mode site job k)

theorem onlyDivergence {w plan es} :
    resolve w es plan = none ↔ Infinite w plan := by
  constructor
  · induction plan generalizing es with
    | accept | reject => simp [resolve]
    | ask q k ih => exact fun h => .asked (ih _ (by rwa [resolve] at h))
    | graph root edges k ih => exact fun h => .walked (ih _ (by rwa [resolve] at h))
    | demand mode site job k ih =>
      rw [resolve]
      cases hit : Host.Process.result job with
      | none => exact fun _ => .running ((Host.Process.diverges _).mp hit)
      | some z =>
        simp only
        cases out : Host.answer mode z.reason with
        | none => simp
        | some vs => exact fun h => .answered hit out (ih _ _ h)
  · intro h
    induction h generalizing es with
    | asked _ ih | walked _ ih => rw [resolve]; exact ih
    | running loop => rw [resolve,(Host.Process.diverges _).mpr loop]
    | answered hit out _ ih => rw [resolve,hit]; simp only [out]; exact ih

theorem accepted {w plan es b} (ok : resolve w es plan = some (.valid b)) :
    ∃ r more, b = runtime r (es ++ more) := by
  induction plan generalizing es with
  | accept r => rw [resolve] at ok; cases ok; exact ⟨r,[],by simp⟩
  | reject => simp [resolve] at ok
  | ask q k ih | graph _ _ k ih => rw [resolve] at ok; exact ih _ ok
  | demand mode site job k ih =>
    rw [resolve] at ok
    split at ok
    · contradiction
    · split at ok
      · simp [badJob] at ok
      · obtain ⟨r,more,eq⟩ := ih _ _ ok
        exact ⟨r,_,eq.trans (by rw [List.append_assoc])⟩

-- A single selected input. All support assumptions come from the
-- public installation profile rather than the reference language.
noncomputable def book (env : Scope.Equipment) (lang : Source) : Book := by
  classical
  exact fun p x =>
    if h : ∃ input, Scope.Entry env p x input then
      (resolve (Physical.effective x) [] (lang p h.choose)).map (h.choose.settings p,·)
    else none

theorem selected {env p x input} (entry : Scope.Entry env p x input) (lang : Source) :
    book env lang p x =
      (resolve (Physical.effective x) [] (lang p input)).map (input.settings p,·) := by
  unfold book
  split
  · rename_i h
    rw [Option.some.inj (h.choose_spec.1.symm.trans entry.1)]
  · rename_i h; exact (h ⟨input,entry⟩).elim

theorem admitted {env lang p x} : (book env lang p x).isSome ↔
    ∃ input, Scope.Entry env p x input ∧ ¬Infinite (Physical.effective x) (lang p input) := by
  by_cases h : ∃ input, Scope.Entry env p x input
  · obtain ⟨input,e⟩ := h
    rw [selected e]
    constructor
    · intro yes
      exact ⟨input,e,fun no => by rw [onlyDivergence.mpr no] at yes; contradiction⟩
    · rintro ⟨other,ok,no⟩
      cases Option.some.inj (e.1.symm.trans ok.1)
      cases got : resolve (Physical.effective x) [] (lang p input) with
      | none => exact (no (onlyDivergence.mp got)).elim
      | some => rfl
  · simp only [book,dite_eq_right h,Option.isSome_none]
    exact iff_of_false (by decide) (fun ⟨_,e,_⟩ => h ⟨_,e⟩)

-- Even arbitrary future extensions of the language cannot add other
-- settings or choose the memory model independently of the actions.
theorem defined {env lang p x opt b} (h : book env lang p x = some (opt,.valid b)) :
    ∃ input r es, Scope.Entry env p x input ∧ opt = input.settings p ∧ b = runtime r es := by
  obtain ⟨input,e,_⟩ := admitted.mp (by rw [h]; rfl : (book env lang p x).isSome)
  rw [selected e] at h
  obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  obtain ⟨r,more,eq⟩ := accepted hit
  exact ⟨_,r,_,e,rfl,eq⟩

end Production.Standard.Flow

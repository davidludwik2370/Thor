import P3DefinitionTotal

/- A source extension supplies a closed plan or defers. It cannot ask
   how another rule would decide the input, nor see a compiler verdict.
   This layer is applied only after the earlier dependency walk. -/
namespace Production.Standard.Extension
open PartC Reviewed Reviewed.Coverage
set_option autoImplicit false

abbrev Reader := Platform → Origins.Prepared → Option Flow.Plan

def applyTo (read : Reader) (rest : Flow.Source) : Flow.Source :=
  fun p i => (read p i).getD (rest p i)

def next (read later : Reader) : Reader :=
  fun p i => read p i <|> later p i

theorem compose (read later : Reader) (rest : Flow.Source) :
    applyTo (next read later) rest = applyTo read (applyTo later rest) := by
  funext p i
  unfold applyTo next
  cases read p i <;> rfl

def FixedBy (read : Reader) (env : Scope.Equipment) (p : Platform) (x : Input) :=
  ∀ a b, standard env (applyTo read a) p x = standard env (applyTo read b) p x

variable {env : Scope.Equipment} {p : Platform} {x : Input} {i : Origins.Prepared}
variable {read later : Reader} {n : Nat}

theorem monotone (stable : FixedBy read env p x) :
    FixedBy (next read later) env p x := by
  intro a b
  rw [compose,compose]
  exact stable _ _

theorem stable (fixed : Fixed env p x) : FixedBy read env p x :=
  fun _ _ => fixed _ _

theorem selected {plan : Flow.Plan} (entry : Scope.Entry env p x i)
    (earlier : probe (Physical.effective x) p (canonical i) n = some .remainder)
    (found : read p (canonical i) = some plan) (rest : Flow.Source) :
    standard env (applyTo read rest) p x =
      (Flow.resolve (Physical.effective x) [] plan).map (i.settings p,·) := by
  rw [delegated entry earlier]
  simp only [applyTo,found,Option.getD_some]

-- Even on the new reader, a gap is witnessed by two completions that
-- differ on the diagnostics. This test checks definition dependence.
theorem missingBy (entry : Scope.Entry env p x i) :
    ¬ FixedBy read env p x ↔ ¬ Fixed env p x ∧ read p (canonical i) = none := by
  constructor
  · intro openCase
    have other : ¬ Fixed env p x := fun yes => openCase (stable yes)
    obtain ⟨n,old⟩ := (missing entry).mp other
    refine ⟨other,?_⟩
    cases found : read p (canonical i) with
    | none => rfl
    | some plan =>
      exact False.elim (openCase (fun a b => (selected entry old found a).trans
        (selected entry old found b).symm))
  · rintro ⟨other,found⟩ fixed
    obtain ⟨n,old⟩ := (missing entry).mp other
    apply other
    intro a b
    have agree := fixed a b
    rw [delegated entry old,delegated entry old] at agree ⊢
    simpa only [applyTo,found,Option.getD_none] using agree

theorem acrossBy {y j} (pair : Same env p x y i j) :
    FixedBy read env p x ↔ FixedBy read env p y := by
  have same : ¬ FixedBy read env p x ↔ ¬ FixedBy read env p y := by
    rw [missingBy pair.first,missingBy pair.second,across pair,pair.inputs]
  exact ⟨fun h => Classical.byContradiction (fun neg => same.mpr neg h),
         fun h => Classical.byContradiction (fun neg => same.mp neg h)⟩

-- Adjacent readers may be interchanged only with evidence of agreement
-- on overlaps. Later readers never silently overrule earlier mistakes.
theorem commute (agree : ∀ p i l r, read p i = some l → later p i = some r → l = r) :
    next read later = next later read := by
  funext p i
  unfold next
  cases left : read p i <;> cases right : later p i <;> try rfl
  exact congrArg some (agree _ _ _ _ left right)

end Production.Standard.Extension

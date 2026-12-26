import P3ExtensionFields

namespace Production.Standard.Extension
open PartC Reviewed Reviewed.Coverage
set_option autoImplicit false

variable {t : Tools} {a : Attempt} {x : Input} {i : Origins.Prepared}
    {c : Argv.Command} {opt : Options} {read : Reader}

-- Agreement on the vet input fixes all three independent attempts.
-- No success, shared cache history or positive verdict is assumed.
theorem joint {ab ar : Attempt} {y z : Input} {j k : Origins.Prepared}
    {buildCmd runCmd : Argv.Command} {decision : Decision}
    (core : Settled read t)
    (known : ∀ extra, standard t.equipment (applyTo read extra) a.platform x = some (opt,decision))
    (fair : Schedule.Fair a.choices) (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (bf : Schedule.Fair ab.choices) (rf : Schedule.Fair ar.choices)
    (sameBuild : Same t.equipment a.platform x y i j)
    (sameRun : Same t.equipment a.platform x z i k)
    (v : Client.Request x c .vet) (w : Client.Request y buildCmd .build)
    (u : Client.Request z runCmd .run) :
    match decision with
    | .valid src => Products t a ab ar x y z runCmd src
    | .invalid first ds => Denial t a x (first::ds) ∧
        Denial t ab y (first::ds) ∧ Denial t ar z (first::ds) := by
  have fixed : FixedBy read t.equipment a.platform x :=
    fun left right => (known left).trans (known right).symm
  have second := (acrossBy sameBuild).mp fixed
  have third := (acrossBy sameRun).mp fixed
  rw [← bp] at second
  rw [← rp] at third
  let other : Flow.Source := fun _ _ => .reject ⟨"","",("",0,0),[]⟩ []
  have src := known other
  obtain ⟨_,initial,finite⟩ := domain.mp (Option.isSome_iff_exists.mpr ⟨_,src⟩)
  cases Option.some.inj (initial.1.symm.trans sameBuild.first.1)
  have result := byRequest (more := applyTo read other) (fixedAt core fixed) (fixedAt core second)
    (fixedAt core third) fair bp rp bf rf sameBuild sameRun v w u finite
  rcases result with ⟨_,_,d,blocked⟩ | ⟨_,d,images⟩
  · cases (Prod.mk.inj (Option.some.inj (src.symm.trans d))).2
    exact blocked
  · cases (Prod.mk.inj (Option.some.inj (src.symm.trans d))).2
    exact images

end Production.Standard.Extension

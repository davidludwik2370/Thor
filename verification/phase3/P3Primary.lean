import P3Services
import P3Ordinary
import P3DefinitionTotal
import P3PathDelivery
import P3VetConfigDelivery

/- Independent ordinary-command target. Agreement is on the entire
   decision (including behavior), never just a shared verdict. -/
namespace Production.Standard.Primary
open PartC Reviewed Reviewed.Coverage
set_option autoImplicit false

def Settled (t : Tools) :=
  ∀ a x c opt d, Schedule.Fair a.choices →
    (∀ more, standard t.equipment more a.platform x = some (opt,d)) →
    Client.Request x c c.action → member c.action → Duty t a x c opt d

def Remaining (t : Tools) (more : Flow.Source) :=
  On (standard t.equipment more) t (fun p x _ => ¬Fixed t.equipment p x)

variable {t : Tools} {more : Flow.Source} {a : Attempt} {x : Input}
    {i : Origins.Prepared} {c : Argv.Command} {opt : Options} {b : Behavior}

theorem fixedAt (core : Settled t) (fixed : Fixed t.equipment a.platform x) :
    At (standard t.equipment more) t a x c := by
  intro o d fair good req sel
  apply core _ _ _ _ _ fair _ req sel
  exact fun other => (fixed other more).trans good

-- Neither direction assumes that all reference rules are finished.
-- When changing a prior rule, recheck the fixed-input proof too.
theorem separate :
    All (standard t.equipment more) t ↔ Settled t ∧ Remaining t more := by
  constructor
  · intro h
    exact ⟨fun u y cmd o d fair src req sel =>
      h u y cmd o d fair (src more) req sel trivial,
      fun u y cmd o d fair src req sel _ => h u y cmd o d fair src req sel trivial⟩
  · rintro ⟨core,rest⟩ u y cmd o d fair src req sel _
    by_cases known : Fixed t.equipment u.platform y
    · exact fixedAt (more := more) core known o d fair src req sel
    · exact rest u y cmd o d fair src req sel known

theorem decomposition :
    Correct (standard t.equipment more) t ↔
      (Settled t ∧ Remaining t more) ∧ Rest (standard t.equipment more) t := by
  rw [factor,separate]

-- The premise that every replacement gives the same reading cannot
-- be removed by quantifying over arbitrary definitions of the gap.
theorem incompatible (entry : Scope.Entry t.equipment a.platform x i)
    (openRule : ¬Fixed t.equipment a.platform x)
    (fair : Schedule.Fair a.choices) (req : Client.Request x c c.action) (sel : member c.action) :
    ¬∀ extra, At (standard t.equipment extra) t a x c := by
  intro blanket
  obtain ⟨n,hit⟩ := (missing entry).mp openRule
  let reason : Cause := ⟨"check","unknown",("",0,1),[]⟩
  have refusal (ds : List Cause) :
      ∃ notices, Native.evaluate t.processor Revision.sources a x = .refused notices ∧
        notices.map cause = reason::ds := by
    let extra : Flow.Source := fun _ _ => .reject reason ds
    have src : standard t.equipment extra a.platform x =
        some (i.settings a.platform,.invalid reason ds) := by
      rw [delegated entry hit]
      rfl
    obtain ⟨ns,_,_,exit,_,_,_,why⟩ := (blanket extra _ _ fair src req sel).1
    exact ⟨ns,exit,why⟩
  obtain ⟨ds,left,h⟩ := refusal []
  obtain ⟨es,right,g⟩ := refusal [reason]
  rw [left] at right
  cases right
  cases h.symm.trans g

-- A proof for the settled inputs constrains the *actual* report and
-- the exact invocation result. No existence of an exit is assumed.
theorem vetting (core : Settled t) (fair : Schedule.Fair a.choices)
    (src : ∀ extra, standard t.equipment extra a.platform x = some (opt,.valid b))
    (req : Client.Request x c .vet) :
    ∃ y log n r, Client.Exit t.processor a x (.done y) log n ∧
      log.sourceWrites = [] ∧ log.reports = [r] ∧ VetDelivery.Findings c r ∧
      VetDelivery.ForSource t.equipment a.platform x b r n ∧
      (Vetting.Configuration.eligible c = false →
        r.verdict = .undetermined ∧ r.trace = [] ∧ n = 0) := by
  have ok := core a x c opt _ fair src ⟨req.1,req.2.1,rfl⟩ (by simp [member,req.2.2])
  obtain ⟨y,_,log,n,_,_,_,exit,_,_,_,_,r,shown,sound,_,consistent⟩ := vet ok req
  -- Instantiate universal agreement only to eliminate it. No behavior
  -- is selected from this fallback.
  have known := src (fun _ _ => .reject ⟨"","",("",0,0),[]⟩ [])
  refine ⟨y,log,n,r,exit,ok.2 _ _ _ exit,shown,VetDelivery.counted consistent,
    (VetDelivery.selected known).mp (VetDelivery.required consistent sound),?_⟩
  intro outside
  have unresolved := VetDelivery.restricted consistent outside
  rw [Vetting.Sound,unresolved] at sound
  exact ⟨unresolved,sound.2.1,sound.1⟩

-- Agreement on the vet input fixes all three independent attempts.
-- No success, shared cache history or positive verdict is assumed.
theorem joint {ab ar : Attempt} {y z : Input} {j k : Origins.Prepared}
    {buildCmd runCmd : Argv.Command} {decision : Decision}
    (core : Settled t)
    (known : ∀ extra, standard t.equipment extra a.platform x = some (opt,decision))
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
  have fixed : Fixed t.equipment a.platform x :=
    fun left right => (known left).trans (known right).symm
  have second := (across sameBuild).mp fixed
  have third := (across sameRun).mp fixed
  rw [← bp] at second
  rw [← rp] at third
  let arbitrary : Flow.Source := fun _ _ => .reject ⟨"","",("",0,0),[]⟩ []
  have src := known arbitrary
  obtain ⟨_,initial,finite⟩ := domain.mp (Option.isSome_iff_exists.mpr ⟨_,src⟩)
  cases Option.some.inj (initial.1.symm.trans sameBuild.first.1)
  have result := byRequest (more := arbitrary) (fixedAt core fixed) (fixedAt core second)
    (fixedAt core third) fair bp rp bf rf sameBuild sameRun v w u finite
  rcases result with ⟨_,_,d,blocked⟩ | ⟨_,d,images⟩
  · cases (Prod.mk.inj (Option.some.inj (src.symm.trans d))).2
    exact blocked
  · cases (Prod.mk.inj (Option.some.inj (src.symm.trans d))).2
    exact images

end Production.Standard.Primary

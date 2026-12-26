import P3Profile
import P3SameProject

namespace Production.Standard.Reviewed
open PartC
set_option autoImplicit false

variable {env : Scope.Equipment} {p : Platform} {x : Input} {i : Origins.Prepared}
  {args : List String} {c : Argv.Command}

-- Only the first physical entry and ordinary argument parsing are needed.
-- In particular the configuration cannot assume the second source decision.
structure Variant (env : Scope.Equipment) (p : Platform) (i : Origins.Prepared)
    (args : List String) (c : Argv.Command) : Prop where
  parse : Argv.parse args = some c
  first : Client.Reading i.command
  second : Client.Reading c
  entry : c.entry = i.command.entry
  flags : c.flags = i.command.flags
  installed : env p (Scope.profile p c)

theorem canonicalReading (ok : Client.Reading i.command) :
    canonical i = {i with command := ⟨.build,i.command.entry,[],i.command.flags,[]⟩} := by
  simp only [canonical,Bool.and_eq_true,List.contains_iff_mem,ok.mode,ok.options,ok.flags,
    and_self,↓reduceIte]

theorem Variant.same (v : Variant env p i args c) (initial : Scope.Entry env p x i) :
    Same env p x {x with argv := args} i {i with command := c} := by
  refine ⟨initial,Client.reselect initial v.parse v.first v.second v.entry v.flags v.installed,?_,rfl⟩
  rw [canonicalReading v.first,canonicalReading (i := {i with command := c}) v.second]
  simp only [v.entry,v.flags]

theorem Variant.select (v : Variant env p i args c) (initial : Scope.Entry env p x i)
    (more : Flow.Source) :
    ∃ decision : Option Decision,
      standard env more p x = decision.map (i.settings p,·) ∧
      standard env more p {x with argv := args} =
        decision.map (({i with command := c} : Origins.Prepared).settings p,·) :=
  sameDecision (v.same initial) more

-- For arbitrary source, not just a family of examples, the same project
-- cannot have a safe verdict and a witnessed violation. The reports can
-- have different detail levels and the executions different histories.
theorem compatibleReports {t : Tools} {more : Flow.Source}
    {a a' : Attempt} {b : Behavior} {opt : Options}
    {first r second r' log log' status status'}
    (correct : Correct (standard t.equipment more) t)
    (initial : Scope.Entry t.equipment a.platform x i)
    (v : Variant t.equipment a.platform i args c)
    (platform : a'.platform = a.platform)
    (fair : Schedule.Fair a.choices) (fair' : Schedule.Fair a'.choices)
    (program : standard t.equipment more a.platform x = some (opt,.valid b))
    (original : Client.Request x i.command .vet)
    (changed : Client.Request {x with argv := args} c .vet)
    (left : Client.Exit t.processor a x (.done first) log status)
    (right : Client.Exit t.processor a' {x with argv := args} (.done second) log' status')
    (one : log.reports = [r]) (other : log'.reports = [r'])
    (safe : r.verdict = .safe) : r'.verdict ≠ .unsafeCode := by
  have again := transfer (v.same initial) program
  rw [← platform] at again
  obtain ⟨_,_,_,_,_,_,_,exit,_,_,_,_,_,shown,sound,_⟩ :=
    correct.vet _ _ _ _ _ fair program original
  obtain ⟨_,_,_,_,_,_,_,exit',_,_,_,_,_,shown',sound',_⟩ :=
    correct.vet _ _ _ _ _ fair' again changed
  obtain ⟨rfl,rfl,_⟩ := Client.unique left exit
  obtain ⟨rfl,rfl,_⟩ := Client.unique right exit'
  rw [one] at shown
  rw [other] at shown'
  cases (List.cons.inj shown).1
  cases (List.cons.inj shown').1
  intro bad
  rw [Vetting.Sound,safe] at sound
  rw [Vetting.Sound,bad] at sound'
  exact Vetting.incompatible sound.2.2.2 sound'.2

end Production.Standard.Reviewed

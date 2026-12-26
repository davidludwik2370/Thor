import P3Installation
import P3Ordinary

namespace Production.Standard.Installation
open PartC
open Reviewed (Products Denial)
set_option autoImplicit false

-- The parsing facts below concern only CLI words. No project lookup,
-- validity, successful compiler run, or availability of another service
-- appears in them. Keep every action and argument in the actual request.
structure Version (base : Argv.Command) (act : ThorShipPlan.Action) where
  argv : List String
  command : Argv.Command
  parse : Argv.parse argv = some command
  member : standard command
  entry : command.entry = base.entry
  flags : command.flags = base.flags
  ordinary : Client.ordinary command
  action : command.action = act

variable {act : ThorShipPlan.Action} {s : Installation}
  {x : Input} {i : Origins.Prepared} {more : Flow.Source} {p : Platform}

def Version.input {c} (v : Version c act) (src : Input) := {src with argv := v.argv}
def Version.opts (v : Version i.command act) (platform : Platform) :=
  ({i with command := v.command} : Origins.Prepared).settings platform

theorem Version.request {c} (v : Version c act) (src : Input) :
    Client.Request (v.input src) v.command act := ⟨v.parse,v.ordinary,v.action⟩

theorem Version.selected (v : Version i.command act)
    (initial : Scope.Entry s.tools.equipment p x i) (a : standard i.command) :
    Reviewed.Same s.tools.equipment p x (v.input x) i {i with command := v.command} :=
  same initial a v.parse v.member v.entry v.flags

theorem Version.decided (v : Version i.command act)
    (initial : Scope.Entry s.tools.equipment p x i) (a : standard i.command) {opt d}
    (chosen : Reviewed.standard s.tools.equipment more p x = some (opt,d)) :
    Reviewed.standard s.tools.equipment more p (v.input x) =
      some (v.opts (i := i) p,d) :=
  Reviewed.transfer (v.selected initial a) chosen

-- Start at a single physical selection. Build and run can use distinct
-- cache histories and interleavings. Check and raw generation are
-- separately observable, and cannot discharge one another's obligations.
theorem together {a ab ar ac ag : Attempt}
    (correct : Correct (Reviewed.standard s.tools.equipment more) s.tools)
    (initial : Scope.Entry s.tools.equipment a.platform x i) (first : standard i.command)
    (vet : Client.Request x i.command .vet)
    (b : Version i.command .build) (r : Version i.command .run)
    (c : Version i.command .check) (g : Version i.command .transpile)
    (bp : ab.platform = a.platform) (rp : ar.platform = a.platform)
    (cp : ac.platform = a.platform) (gp : ag.platform = a.platform)
    (fa : Schedule.Fair a.choices) (fb : Schedule.Fair ab.choices)
    (fr : Schedule.Fair ar.choices) (fc : Schedule.Fair ac.choices)
    (fg : Schedule.Fair ag.choices)
    (finite : (Reference.readFile a.platform i).isSome ∨
      ¬Flow.Infinite (Physical.effective x) (Blocks.extend (Reviewed.sharedSource more) a.platform i)) :
    (∃ fault rest, Reviewed.standard s.tools.equipment more a.platform x =
        some (i.settings a.platform,.invalid fault rest) ∧
      Denial s.tools a x (fault::rest) ∧ Denial s.tools ab (b.input x) (fault::rest) ∧
      Denial s.tools ar (r.input x) (fault::rest) ∧
      Refusal s.tools ac (c.input x) (c.opts (i := i) ac.platform) fault rest ∧
      Refusal s.tools ag (g.input x) (g.opts (i := i) ag.platform) fault rest) ∨
    (∃ source, Reviewed.standard s.tools.equipment more a.platform x =
        some (i.settings a.platform,.valid source) ∧
      Products s.tools a ab ar x (b.input x) (r.input x) r.command source ∧
      (∃ y dst, Native.evaluate s.processor Revision.sources ac (c.input x) = .done y ∧
        Preserved source dst y ∧ Checked s.tools ac (c.input x) y dst) ∧
      ∃ y dst, Native.evaluate s.processor Revision.sources ag (g.input x) = .done y ∧
        Preserved source dst y ∧ generationOnly y ∧
        Direct s.tools ag (g.input x) (g.opts (i := i) ag.platform) y (some dst)) := by
  rcases Reviewed.ordinary correct fa bp rp fb fr (b.selected initial first)
      (r.selected initial first) vet (b.request x) (r.request x) finite with
    ⟨fault,rest,h,badV,badB,badR⟩ | ⟨source,h,products⟩
  · have check := c.decided initial first h
    have gen := g.decided initial first h
    rw [← cp] at check
    rw [← gp] at gen
    exact .inl ⟨fault,rest,h,badV,badB,badR,correct.invalid _ _ _ _ _ fc check,
      correct.invalid _ _ _ _ _ fg gen⟩
  · have check := c.decided initial first h
    have gen := g.decided initial first h
    rw [← cp] at check
    rw [← gp] at gen
    obtain ⟨y,d,exit,ok,_,checked⟩ := correct.valid _ _ _ _ fc check
    obtain ⟨z,e,endGen,pres,only,_⟩ := correct.valid _ _ _ _ fg gen
    have cg : ¬generation (c.input x) := by
      simp [generation,Version.input,Argv.action c.parse,c.action,ThorShipPlan.name]
    have gg : generation (g.input x) := by
      simp [generation,Version.input,Argv.action g.parse,g.action,ThorShipPlan.name]
    exact .inr ⟨source,h,products,⟨y,d,exit,ok,checked cg⟩,z,e,endGen,pres,only gg⟩

end Production.Standard.Installation

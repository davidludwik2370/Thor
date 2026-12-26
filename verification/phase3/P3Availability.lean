import P3Joint

namespace Production.Standard.Installation
open PartC
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {s : Installation} {more : Flow.Source}

def quad (act : ThorShipPlan.Action) : Argv.Command := ⟨act,"quad.thor",[],[],[]⟩
def command (act : ThorShipPlan.Action) := [ThorShipPlan.name act,"quad.thor"]
def modes : List ThorShipPlan.Action := [.build,.run,.vet,.check,.transpile]

theorem simple {act} (h : act ∈ modes) :
    Argv.parse (command act) = some (quad act) ∧ standard (quad act) = true ∧
      Client.ordinary (quad act) = true := by
  simp only [modes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def covers (s : Installation) (more : Flow.Source) (p : Platform) (x : Input)
    (d : Decision) :=
  ∀ act ∈ modes, ∃ opt, Reviewed.standard s.tools.equipment more p
    {x with argv := command act} = some (opt,d)

-- The witnesses required by Correct start at generation. At the chosen
-- installation all five real CLI spellings are now forced into the book,
-- including the same rejection cause and related locations on bad input.
theorem everyAction {p x opt d} (args : x.argv = command .transpile)
    (used : Reviewed.standard s.tools.equipment more p x = some (opt,d)) :
    covers s more p x d := by
  obtain ⟨i,initial,_⟩ := Reviewed.domain.mp (Option.isSome_iff_exists.mpr ⟨_,used⟩)
  have selected : Argv.parse x.argv = some i.command := (Origins.prepared initial.1).1
  have gen := simple (act := .transpile) (by simp [modes])
  rw [args,gen.1] at selected
  have source := (Option.some.inj selected).symm
  intro act supported
  obtain ⟨parse,common,_⟩ := simple supported
  exact ⟨_,transfer initial (source.symm ▸ gen.2.1) parse common
    (by rw [source]; rfl) (by rw [source]; rfl) used⟩

theorem mandatory (correct : Correct (Reviewed.standard s.tools.equipment more) s.tools) :
    ∃ p x first rest, Witness.plain "quad.thor" Pilot.forbidden x ∧
      covers s more p x (.invalid first rest) := by
  obtain ⟨p,x,_,first,rest,body,used,_⟩ := correct.mandatory
  exact ⟨p,x,first,rest,body,everyAction body.1 used⟩

-- No supplied platform, successful compile, source derivation, selected
-- filename, executable or memory verdict appears in the premises here.
-- Keep the quantifier over every fair attempt, even with a warm history.
theorem active (correct : Correct (Reviewed.standard s.tools.equipment more) s.tools) :
    ∃ p x b, Witness.plain "quad.thor" Pilot.source x ∧ covers s more p x (.valid b) ∧
      ∀ a : Attempt, a.platform = p → Schedule.Fair a.choices →
        (∃ tool, Delivered s.tools a {x with argv := command .build} b
          (Build s.tools a {x with argv := command .build} b (quad .build) tool)) ∧
        (∃ tool, Delivered s.tools a {x with argv := command .run} b
          (Run s.tools a {x with argv := command .run} b (quad .run) tool)) ∧
        Delivered s.tools a {x with argv := command .vet} b
          (fun _ => Client.Vetted b.memory (quad .vet)) := by
  obtain ⟨p,x,_,b,_,body,used,_,_⟩ := correct.ordinary
  have all := everyAction (s := s) body.1 used
  refine ⟨p,x,b,body,all,?_⟩
  intro a platform fair
  subst p
  obtain ⟨_,build⟩ := all .build (by simp [modes])
  obtain ⟨_,run⟩ := all .run (by simp [modes])
  obtain ⟨_,vet⟩ := all .vet (by simp [modes])
  exact ⟨⟨_,correct.build _ _ _ _ _ fair build ⟨(simple (act := .build) (by simp [modes])).1,rfl,rfl⟩⟩,
         ⟨_,correct.run _ _ _ _ _ fair run ⟨(simple (act := .run) (by simp [modes])).1,rfl,rfl⟩⟩,
         correct.vet _ _ _ _ _ fair vet ⟨(simple (act := .vet) (by simp [modes])).1,rfl,rfl⟩⟩

end Production.Standard.Installation

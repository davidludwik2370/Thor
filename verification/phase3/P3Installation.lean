import P3Presentation

/- Bare build, run, vet, check and transpile are services of one
   installation. Support is a property of the platform, actual Odin
   tool and collection configuration. It cannot depend on which member
   of this group the user invoked. Keep the complete profile for less
   ordinary requests, including changing the cache directory. -/
namespace Production.Standard
open PartC
set_option autoImplicit false

structure Installation where
  processor : Native.Processor
  odin : Odin.Engine
  supported : Platform → String → List String → Prop
  special : Scope.Equipment

namespace Installation

def family (q : Scope.Profile) :=
  [.build,.run,.vet,.check,.transpile].contains q.action &&
    q.options.all (fun f => Client.presentation q.action f && f.head != "--cache-dir") &&
    q.flags.all (fun f => (Argv.collection f).isSome)

def equipment (s : Installation) (p : Platform) (q : Scope.Profile) :=
  if family q then s.supported p q.tool q.flags else s.special p q

def tools (s : Installation) : Tools := ⟨s.processor,s.odin,s.equipment⟩

variable {s : Installation} {p : Platform} {c d : Argv.Command}

theorem shared {q : Scope.Profile} (h : family q) :
    s.tools.equipment p q ↔ s.supported p q.tool q.flags := by
  simp [tools,equipment,h]

theorem separate {q : Scope.Profile} (h : family q = false) :
    s.tools.equipment p q ↔ s.special p q := by
  simp [tools,equipment,h]

def standard (c : Argv.Command) :=
  family ⟨c.action,"",c.options,c.flags⟩

theorem reading (ok : standard c) : Client.Reading c := by
  simp only [standard,family,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at ok
  exact ⟨ok.1.1,List.all_eq_true.mpr (fun f m => (ok.1.2 f m).1),List.all_eq_true.mpr ok.2⟩

theorem supportedTogether (a : standard c) (b : standard d)
    (flags : d.flags = c.flags) :
    s.tools.equipment p (Scope.profile p c) ↔
      s.tools.equipment p (Scope.profile p d) := by
  have x : family (Scope.profile p c) := a
  have y : family (Scope.profile p d) := b
  rw [shared x,shared y]
  simp only [Scope.profile,Origins.tool,(reading a).toolDefault,(reading b).toolDefault,flags]

-- One physically selected project is enough. Do not assume that
-- parsing, selecting imports, compiling or running another one works.
theorem same {x : Input} {i : Origins.Prepared} {args}
    (initial : Scope.Entry s.tools.equipment p x i) (a : standard i.command)
    (parse : Argv.parse args = some d) (b : standard d)
    (entry : d.entry = i.command.entry) (flags : d.flags = i.command.flags) :
    Reviewed.Same s.tools.equipment p x {x with argv := args} i {i with command := d} :=
  Reviewed.Variant.same ⟨parse,reading a,reading b,entry,flags,
    (supportedTogether a b flags).mp initial.2.2.2⟩ initial

theorem transfer {x : Input} {i : Origins.Prepared} {args opt answer more}
    (initial : Scope.Entry s.tools.equipment p x i) (a : standard i.command)
    (parse : Argv.parse args = some d) (b : standard d)
    (entry : d.entry = i.command.entry) (flags : d.flags = i.command.flags)
    (decided : Reviewed.standard s.tools.equipment more p x = some (opt,answer)) :
    Reviewed.standard s.tools.equipment more p {x with argv := args} =
      some (({i with command := d} : Origins.Prepared).settings p,answer) :=
  Reviewed.transfer (same initial a parse b entry flags) decided

end Installation
end Production.Standard

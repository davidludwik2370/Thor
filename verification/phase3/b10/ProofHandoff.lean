import ProductionBinding
import Sufficiency

namespace Production.Standard.Final.Binding
open Boundary Boundary.Contracts Boundary.Correspondence
set_option autoImplicit false

-- Take just the conclusion of a projection. A field with a dependency
-- on the enclosing proof cannot silently become an extra hypothesis.
private def duty {P Q : Prop} (_ : P → Q) : Prop := Q

structure Before (s : Specification) : Prop where
  consistent : duty (@Live.consistent s)
  rust : duty (@Live.rust s)
  odin : duty (@Live.odin s)

structure After (s : Specification) (o : Observer) (w : World) : Prop where
  built : duty (@Link.built s o w)
  defined : duty (@Link.defined s o w)
  loaded : duty (@Link.loaded s o w)
  observedRuns : duty (@Link.observedRuns s o w)
  services : duty (@Link.services s o w)
  emitted : duty (@Link.emitted s o w)
  returned : duty (@Link.returned s o w)
  ordinaryDomain : OrdinaryDomain s w

structure Reading (src : Source) (env : Scope.Equipment) : Prop where
  read : duty (@Coverage.read src env)
  grounded : duty (@Coverage.grounded src env)
  classified : duty (@Coverage.classified src env)
  faults : duty (@Coverage.faults src env)
  agreement : duty (@Coverage.agreement src env)
  literals : duty (@Coverage.literals src env)

structure Commands (b : Book) (t : Tools) : Prop where
  valid : duty (@Correct.valid b t)
  invalid : duty (@Correct.invalid b t)
  build : duty (@Correct.build b t)
  run : duty (@Correct.run b t)
  vet : duty (@Correct.vet b t)
  rejected : duty (@Correct.rejected b t)
  edits : duty (@Correct.edits b t)
  locals : duty (@Correct.locals b t)
  ordinary : duty (@Correct.ordinary b t)
  warning : duty (@Correct.warning b t)
  mandatory : duty (@Correct.mandatory b t)

def Duties (e : Imports) (o : Observer) :=
  ∀ mode : Deployment.Recipe,
    let s := specifications (documented e) mode
    Before s ∧ ∀ w, Laws s w →
      let spec := {s with resolve := Deployment.issue mode s.resolve}
      let physical := {w with cargo := Deployment.issue mode w.cargo}
      let src := reviewedSource spec.native
      let tools := (endpoint physical o).tools
      After spec o physical ∧ Reading src tools.equipment ∧
        Commands (book src tools.equipment) tools

-- Bidirectional to check that the handoff hides no additional work.
theorem exactSlots (e : Imports) :
    (∃ o, Duties e o) ↔ ProductionStatement (documented e) := by
  constructor
  · rintro ⟨o,all⟩
    refine ⟨o,fun mode => ?_⟩
    obtain ⟨a,rest⟩ := all mode
    refine ⟨⟨a.consistent,a.rust,a.odin⟩,?_⟩
    intro w laws
    obtain ⟨l,c,d⟩ := rest w laws
    exact ⟨⟨l.built,l.defined,l.loaded,l.observedRuns,l.services,l.emitted,l.returned⟩,
      l.ordinaryDomain,
      ⟨c.read,c.grounded,c.classified,c.faults,c.agreement,c.literals⟩,
      ⟨d.valid,d.invalid,d.build,d.run,d.vet,d.rejected,d.edits,d.locals,d.ordinary,
        d.warning,d.mandatory⟩⟩
  · rintro ⟨o,all⟩
    refine ⟨o,fun mode => ?_⟩
    obtain ⟨a,rest⟩ := all mode
    refine ⟨⟨a.consistent,a.rust,a.odin⟩,?_⟩
    intro w laws
    obtain ⟨l,ord,c,d⟩ := rest w laws
    exact ⟨⟨l.built,l.defined,l.loaded,l.observedRuns,l.services,l.emitted,l.returned,ord⟩,
      ⟨c.read,c.grounded,c.classified,c.faults,c.agreement,c.literals⟩,
      ⟨d.valid,d.invalid,d.build,d.run,d.vet,d.rejected,d.edits,d.locals,d.ordinary,
        d.warning,d.mandatory⟩⟩

-- A pointwise implication, not a claim that all possible toolchains
-- satisfy the premises. The conclusion uses the original three inputs
-- directly, independently of the assembly of the production statement.
theorem handoff (e : Imports) (o : Observer) (h : Duties e o) :
    Audit.Guarantee (deploy e.host) (Rust.language e.rust) (Odin.language e.odin) :=
  Audit.sufficient (documented e) ((exactSlots e).mp ⟨o,h⟩)

end Production.Standard.Final.Binding

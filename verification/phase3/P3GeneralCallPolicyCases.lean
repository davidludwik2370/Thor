import P3GeneralCallPolicy
import P3GeneralConditionCases
import P3GeneralCommandCases

namespace Production.Standard.General.Source.Sequence.Static.Tests
open PartC Application Conditions Conditions.Tests Callable.Examples Control.Cases Functions.Cases
open Sequence.Tests (good different declined)
set_option autoImplicit false

def proposals := [proposal 5 0,proposal 4 9]
def input (ps : List Proposal) : SiteInfo where
  atUse := site 36
  need := .explicitValue
  program :=
    {permissions := (exampleProgram true).permissions,
     head := table, body := fun _ => none, edges := fun _ => False,
     effects := fun k e => k = instanceKey 4 ∧ e = .random}
  candidates := some ps
  arguments _ := ⟨true,true,true,true⟩
  host key := if key = instanceKey 4 then Host.Tests.recurse.process else Sequence.Tests.two

def later (_ : List Value) (_ : Shared) := good

-- The higher-ranked but ineligible proposal must not provide a
-- different (here empty) set of effects or determine the job.
theorem chosen :
    Static.compile (input proposals) true declined different later =
      some (.stage (job (input proposals) (body 4)) declined different later) :=
  builds (cell := ⟨body 4,some (instanceKey 4)⟩) rfl ranked.1 _ _ _

theorem stopped (debug es) :
    finish ⟨.override,debug⟩ (.stage (job (input proposals) (body 4)) declined different later) es =
      .error ⟨"check","phase-run",site 36,[]⟩ [] := by
  refine mandatory rfl (by decide) ?_ _ _ _ _
  intro demand run
  have bad := Staging.transitive (mode := .override) (debug := debug) (active := true)
    (need := .explicitValue) (Callable.allEffects (Functions.graph (input proposals).program)
    (body 4) ((input proposals).arguments (body 4).key)) run
    (e := .random) (.localEffect ⟨rfl,rfl⟩)
  contradiction

def missing : Proposal := {proposal 5 0 with requirement := .member (.parameter "absent") []}

theorem incomplete :
    Static.compile (input [proposal 4 9,missing]) true good good later = none ∧
    Static.compile (input [proposal 4 9,missing]) false good different later = some good :=
  ⟨pending (p := missing) (ps := [proposal 4 9,missing]) rfl (List.mem_cons_of_mem _ List.mem_cons_self) rfl _ _ _,rfl⟩

theorem noList :
    let s := {input proposals with candidates := none}
    Static.compile s true good different later = none ∧
    Static.compile s false good different later = some good := ⟨rfl,rfl⟩

theorem noMatch :
    Static.compile (input [proposal 5 0]) true good good later =
      some (.invalid ⟨"check","fn-specialize",site 36,[]⟩ []) := by
  have cs : collect [proposal 5 0] = some [] := by simp [collect,five]
  simp only [Static.compile,show (input [proposal 5 0]).candidates = some [proposal 5 0] from rfl,Option.bind,cs]
  rfl

def tied : Proposal := {proposal 5 9 with requirement := .literal true}
theorem ambiguous :
    Static.compile (input [proposal 4 9,tied]) true good good later =
      some (.invalid ⟨"check","fn-specialize",site 36,[site 23,site 23]⟩ []) := by
  have cs : collect [proposal 4 9,tied] =
      some [candidate (proposal 4 9),candidate tied] := by
    simp only [collect,four]
    rfl
  simp only [Static.compile,show (input [proposal 4 9,tied]).candidates = some [proposal 4 9,tied] from rfl,Option.bind,cs]
  rfl

end Production.Standard.General.Source.Sequence.Static.Tests


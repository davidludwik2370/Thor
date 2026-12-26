import P3GeneralCandidates
import P3GeneralCallPolicyCases
import P3GeneralFoldOriginCases

namespace Production.Standard.General.Source.Sequence.Fold.Choices.Tests
open PartC Reference.Surface Application Conditions.Tests Functions.Cases Control.Cases
open Sequence.Tests (good different)
set_option autoImplicit false

def call : Invocation := ⟨"f",[]⟩
def group : Names.Entry :=
  ⟨"f",site 30,.fileOnly,[instanceKey 5,instanceKey 4]⟩
def word : Origin.NameAt := ⟨[("f",.original group)],"f",none⟩
def env (c : Packages.Context) : Origin.Environment := ⟨c,[],fun _ => .declaration⟩
def target (c : Packages.Context) : Target :=
  .named (env c) word group (.terminal rfl rfl) rfl

def assess (second : Option Answer) : Check := fun p written spread m =>
  if p != site 36 || written.callee != "f" || spread then none
  else if m == .fixed (instanceKey 5) then some (.applicable Static.Tests.tied)
  else second

def answers (c : Packages.Context) (second : Option Answer) :=
  candidates (some (target c)) (assess second) (site 36) call false

-- An answered sibling (including a plausible winner) cannot turn a
-- missing check into success, ambiguity, or a no-match diagnostic.
theorem coverage (c : Packages.Context) :
    answers c none = none ∧
    answers c (some .inapplicable) = some [Static.Tests.tied] ∧
    answers c (some (.applicable (proposal 4 9))) =
      some [Static.Tests.tied,proposal 4 9] ∧
    answers c (some (.applicable (proposal 5 0))) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem notChosen (c : Packages.Context) :
    let s := {Static.Tests.input [] with candidates := answers c none}
    Static.compile s true good different Static.Tests.later = none ∧
    Static.compile s false good different Static.Tests.later = some good :=
  ⟨rfl,rfl⟩

theorem allFailed (c : Packages.Context) :
    let complete := candidates (some (target c)) (fun _ _ _ _ => some .inapplicable) (site 36) call false
    let s := {Static.Tests.input [] with candidates := complete}
    Static.compile s true good different Static.Tests.later =
      some (.invalid ⟨"check","fn-specialize",site 36,[]⟩ []) := rfl

theorem tied (c : Packages.Context) :
    let s := {Static.Tests.input [] with candidates := answers c (some (.applicable (proposal 4 9)))}
    Static.compile s true good good Static.Tests.later =
      some (.invalid ⟨"check","fn-specialize",site 36,[site 23,site 23]⟩ []) := by
  have collected : Conditions.collect [Static.Tests.tied,proposal 4 9] =
      some [Conditions.candidate Static.Tests.tied,Conditions.candidate (proposal 4 9)] := by
    simp only [Conditions.collect,four]
    rfl
  change Static.compile (Static.Tests.input [Static.Tests.tied,proposal 4 9]) _ _ _ _ = _
  simp only [Static.compile,show (Static.Tests.input [Static.Tests.tied,proposal 4 9]).candidates =
    some [Static.Tests.tied,proposal 4 9] from rfl,Option.bind,collected]
  rfl

theorem fixedCall (c : Packages.Context) :
    let f := assess (some (.applicable (proposal 4 9)))
    candidates none f (site 36) call false = none ∧
    candidates (some (target c)) f (site 38) call false = none ∧
    candidates (some (target c)) f (site 36) ⟨"other",[]⟩ false = none ∧
    candidates (some (target c)) f (site 36) call true = none ∧
    candidates (some (.direct (instanceKey 4))) f (site 36) call false =
      some [proposal 4 9] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem declaration :
    gather (fun _ => some (.applicable (proposal 4 9))) [.single (site 23)] =
      some [proposal 4 9] ∧
    gather (fun _ => some (.applicable (proposal 4 9))) [.single (site 24)] = none ∧
    gather (fun _ => some (.applicable (proposal 4 9))) [.fixed (instanceKey 5)] = none :=
  ⟨rfl,rfl,rfl⟩

-- Transparent aliases retain the original group. A stored callback of
-- the same spelling cannot be used as a synonym for this declaration.
theorem alias (c : Packages.Context) :
    let e := Origin.Tests.source c (.alias word)
    ∃ proof : Origin.Denotes e Origin.Tests.useAlias (.original group),
      members (.named e Origin.Tests.useAlias group proof rfl) =
        [.fixed (instanceKey 5),.fixed (instanceKey 4)] := by
  exact ⟨.follow (a := .original Origin.Tests.localName) (y := word) rfl rfl
    (.terminal rfl rfl),rfl⟩

theorem storage (c : Packages.Context) :
    ¬Origin.Denotes (Origin.Tests.source c .storage) Origin.Tests.useAlias
      (.original group) := by
  intro wrong
  have other := Origin.unique wrong
    (Origin.Denotes.terminal (a := .original Origin.Tests.localName) rfl rfl)
  exact (by decide : Origin.Binding.original group ≠ .original Origin.Tests.localName) other

end Production.Standard.General.Source.Sequence.Fold.Choices.Tests

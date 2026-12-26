import P3FloorDelivery
import P3ClientTests

namespace Production.Standard.Installation.Floor.Tests
open PartC
set_option autoImplicit false

-- A scalar package with an empty main satisfies the stronger startup
-- condition for arbitrary arguments and initial input bytes.
def ok := Reference.scalar Reference.Tests.sample

theorem accepted : Literal.Expected ok :=
  ⟨fun _ _ _ => ⟨rfl,fun o => ⟨fun eq => (Option.some.inj eq).symm,
    fun eq => by cases eq; rfl⟩⟩,fun _ => Iff.rfl,Reference.noAccess⟩

-- The former empty-input condition could not distinguish any of
-- these three changes. An answer on one invocation is insufficient.
def restricted : Behavior := {ok with permits := fun i => i = Literal.start}
def consumed : Behavior := {ok with may := fun _ o => o = Literal.result}
def mismatch : Behavior := {ok with memory := Client.Tests.exampleSource true}

def old (b : Behavior) :=
  b.permits Literal.start ∧ (∀ es, b.host es → es = []) ∧
    ∀ o, b.may Literal.start o → o = Literal.result

example : old restricted ∧ old consumed ∧ old mismatch :=
  ⟨⟨rfl,accepted.basic.2⟩,⟨accepted.basic.1,accepted.basic.2.1,fun _ e => e⟩,accepted.basic⟩

example : ¬Literal.Expected restricted := by
  intro h
  have err : Context.start ["x"] Literal.initial = Literal.start :=
    (h.startup ["x"] [] (by simp [Scope.bytes])).1
  cases err

example : ¬Literal.Expected consumed := by
  intro h
  have err := ((h.startup [] [65] (by simp [Scope.bytes])).2 Literal.result).mp rfl
  cases err

example : ¬Literal.Expected mismatch := fun h =>
  Vetting.incompatible h.safe Client.Tests.actualTrace

example : ¬Verdict ⟨.unsafeCode,[],0,0,0,0,[],Client.Tests.analysisOf [.ended]⟩ := by simp [Verdict]
example : ¬Verdict ⟨.undetermined,[],0,0,0,0,[],Client.Tests.analysisOf [.ended]⟩ := by simp [Verdict]
example : ¬Verdict ⟨.safe,[],1,0,0,0,[],Client.Tests.analysisOf [.ended]⟩ := by simp [Verdict]
example : Verdict ⟨.undetermined,[],1,0,0,0,[],Client.Tests.analysisOf [.blocked]⟩ := by simp [Verdict]
example : Verdict ⟨.safe,[],0,0,0,0,[],Client.Tests.analysisOf [.ended]⟩ := by simp [Verdict]

end Production.Standard.Installation.Floor.Tests

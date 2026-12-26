import P3GeneralFoldEffects

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- The first choice terminates silently. A different choice reaches a
-- print followed by failure. A single successful sample would miss it.
def sample : Control.Project Value := ⟨8,by decide,fun _ => none,fun _ => none,id⟩
def stopNow : Control.Term Value := .action (.stop (.failed "late failure"))
def writeLine : Control.Term Value := .action (.advance none (some (.io "stdout" [10])) stopNow)
def sampleEntry (action : Control.Term Value) :=
  Control.config sample ⟨Literal.initial,1⟩ action [] 0
def fork := sampleEntry (.choose fun n => if n == 0 then .finish (.normal []) else writeLine)

theorem notJustFirst {g k} (closed : Covers fork g k) : Staging.Has g k .io := by
  let branch : Flow.Move sample.machine := ⟨none,none,none,sampleEntry writeLine⟩
  let io : Flow.Move sample.machine :=
    ⟨none,none,some (.io "stdout" [10]),sampleEntry stopNow⟩
  have root : Vetting.Reach (fromEntry fork) fork [] := .start (show fork = fork from rfl)
  have taken : Vetting.Reach (fromEntry fork) (sampleEntry writeLine) ([] ++ (none : Option Site).toList) :=
    .next (q := fork) (op := none) (site := none) (trace := []) root
      ⟨branch,⟨1,rfl⟩,rfl,rfl,rfl⟩ (by intro a impossible; contradiction)
  exact closed _ _ taken io ⟨0,rfl⟩ .io (.output (port := "stdout") (bytes := [10]) rfl)

theorem incomplete :
    ¬Covers fork ⟨fun _ _ => False,fun _ _ => False⟩ (("fork.thor",0,1),[]) := by
  intro closed
  cases notJustFirst closed with
  | localEffect no => exact no
  | inherits no _ => exact no

-- The same write is local on fresh storage and escaping on input.
def touch (g : Nat) : Flow.Move sample.machine :=
  ⟨none,some (.write ⟨⟨0,g,0⟩,1,true,none⟩ 0 1),none,sampleEntry stopNow⟩

theorem firstGeneration :
    localWrite fork.1 fork (touch 1) ∧
    Observed fork.1 fork (touch 0) .escapingWrite := by
  constructor
  · intro _ w lookup
    cases lookup
    exact Nat.le_refl 1
  · apply Observed.change
    intro ok
    exact Nat.not_succ_le_zero 0 (ok trivial ⟨⟨0,0,0⟩,1,true,none⟩ rfl)

end Production.Standard.General.Source.Sequence.Fold

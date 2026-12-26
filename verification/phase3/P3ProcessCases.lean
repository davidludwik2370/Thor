import P3ProcessDelivery

namespace Production.Standard.Provision.Process.Tests
open PartC Native
set_option autoImplicit false

def s : Session := ⟨1,true,[.visit .fork,.finding .possible,.visit .ended,
  .finding .cleanupStop,.reason ("unresolved",none),.visit .blocked,.finding .possible]⟩
def partialDisplay : Display := ⟨.undetermined,[],1,0,2,1,[]⟩
def report := partialDisplay.attach (s.result true)
def command : Argv.Command := ⟨.vet,".",[],[],[]⟩
def site : PartC.Site := ("main.thor",41,49)
def bad : Session := ⟨1,true,[.visit (.violation [site])]⟩

example : report.analysis.visits = [.fork,.ended,.blocked] := by decide +kernel
example : report.analysis.cleanup = [.possible,.cleanupStop,.possible] := by decide +kernel
example : Vetting.Replay.consistent command report = true := by decide +kernel
example : Vetting.Replay.consistent command {report with verdict := .safe} = false := by decide +kernel
example : Vetting.Replay.consistent command {report with possibleLeaks := 3, cleanupStops := 0} =
    false := by decide +kernel
example : Vetting.Replay.consistent command {report with gaps := 0} = false := by decide +kernel
example : Vetting.Replay.consistent command {report with shown := [("unresolved",none)]} =
    false := by decide +kernel
example : Vetting.Replay.prediction (bad.result true) = some (.unsafeCode,[site]) := by decide +kernel
example : Vetting.Replay.prediction (bad.result false) = some (.undetermined,[]) := by decide +kernel
example : account none (.printed true partialDisplay) = none := rfl
example : account none (.evidence (.visit .invariant)) = none := rfl
example : account (some bad) (.start 1 true) = none := rfl
example : account (some bad) .discard = some (none,none) := rfl
example : account none (.start 1 true) = some (some ⟨1,true,[]⟩,none) := rfl
example : account (some s) (.printed true partialDisplay) = some (none,some report) := rfl
example : account (some bad) (.printed true partialDisplay) ≠ some (none,some report) :=
  by decide +kernel

def child : Spawn := ⟨⟨"main",[1,2,3]⟩,"root",["one"],[65],true,true⟩
def normal := Observation.finite [] (.returned []) Literal.initial
def code := Observation.finite [] (.exit 7) Literal.initial
def forever := Observation.infinite (fun _ => .io "stdout" [1])
def crashed := Observation.finite [] (.trapped site "bounds") Literal.initial

example : notify normal = .exited 0 := rfl
example : notify code = .exited 7 := rfl
example : notify crashed = .abnormal := rfl
example : notify forever = .alive := rfl
example : notify (.silent [.io "stdout" [1]]) = .alive := rfl

def follow : Parent where
  State := Bool
  step ready msg :=
    if !ready then .next true else
    match msg with
    | .exited n => .exit n
    | .abnormal => .exit 1
    | .alive => .next true

theorem waited : follow.Outcome false (notify code) (some 7) :=
  Parent.Stops.more (r := true) rfl (.done rfl)

theorem noZero : ¬follow.Outcome false (notify code) (some 0) := by
  intro h
  have wrong := Parent.exactStatus waited h
  contradiction

theorem never : follow.Outcome true (notify forever) none :=
  ⟨fun _ => true,rfl,fun _ => rfl⟩

example (n : Int) : ¬follow.Outcome true (notify forever) (some n) := by
  intro h
  have wrong := Parent.exactStatus never h
  contradiction

-- A bad parent is representable. One cannot turn the waiting rule into
-- a tautology by deriving a zero status when the child exits with 7.
def swallowed : Parent where
  State := Unit
  step _ _ := .exit 0

theorem wrongParent : swallowed.Outcome () (notify code) (some 0) ∧
    ¬Client.shell code (some 0) := by
  refine ⟨Parent.Stops.done rfl,?_⟩
  change ¬(some (0 : Int) = some 7)
  decide

variable (k : Kernel) (w : k.parent.State) (q : k.State)
example : project (k := k) (some s) (.transfer child w) = .fault invalid := rfl
example : project (k := k) (some s) (.exit 0 none) = .fault invalid := rfl
example : project (k := k) none (.analysis (.printed true partialDisplay) q) = .fault invalid := rfl
example : project (k := k) none (.transfer child w) =
    .next (some (.spawn child)) (.waiting child w) := rfl
example : ¬k.continueAt (.running q none) child normal (some 0) := id
example (n) : ¬k.continueAt (.waiting child w) {child with stdin := []} code n := by
  intro h
  have e : ({child with stdin := []} : Spawn) = child := h.1
  revert e
  decide +kernel

end Production.Standard.Provision.Process.Tests

import P3CalibrationCases
import P3PackageCases
import P3EditedCommands

/- A well-formed edit can change an observable that mentions its own
   source position. Moving diagnostic locations cannot repair stdout. -/
namespace Production.Standard.Packages.MetadataEdit
open PartC Flow Corrections Calibration
open Reviewed.Tests (ask prepared)
open RequestTests (host)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 30000000

def before := include_str "fixtures/metadata_edit/before.thor"
def after := include_str "fixtures/metadata_edit/after.thor"
def written : Native.SourceWrite := ⟨"/p","main.thor",spelling before,spelling after⟩
def edits : List Change := [⟨31,50,[]⟩]
def prints (a b : Nat) := [a,b].map (fun i => Blocks.newline (BitVec.ofNat 64 i))

theorem plausible : replay written edits = true := by decide +kernel

-- A control for the same unused import. Retaining its terminator
-- preserves the two observed lines. This alone would not establish
-- equivalence on all configurations or for different metadata fields.
def retained : String := Tests.substitute before "import \"core:math\"" ""
example : replay {written with updated := spelling retained} [⟨31,49,[]⟩] = true := by decide +kernel
example : trial retained 80 150 = some (prints 6 7) := by decide +kernel
theorem prior : trial before 80 150 = some (prints 6 7) := by decide +kernel
theorem next : trial after 80 150 = some (prints 5 6) := by decide +kernel

-- Arbitrary accepted programs, inputs and edit scripts. Standard output
-- of a normal return is independent of the diagnostic span map.
theorem sameOutput {s t xs ys n m f g} (x : Accepted s xs n f) (y : Accepted t ys m g)
    (plan : Script) (eq : Editing.Equivalent plan (runtime f.runtime []) (runtime g.runtime [])) :
    xs = ys := by
  have ret := checked (r := g.runtime) (fun _ _ => rfl) (y.begins [] []) (y.terminates []) []
  have observedLeft : (runtime f.runtime []).may (initial [] [])
      (.finite xs (.returned []) Literal.initial) :=
    ⟨_,x.begins [] [],.inl (Flow.observed x.ran)⟩
  have allowed := (eq.2.2.2.1 (initial [] []) (by rw [eq.2.1]; exact ret.1)
    (.finite xs (.returned []) Literal.initial)).1.mpr ⟨_,observedLeft,rfl⟩
  exact (Observation.finite.inj (ret.2 _ allowed)).1

theorem disk :
    revised (ask before .run) [written] = ask after .run := by
  have update : applyDisk [written] (Reference.Tests.disk (spelling before)) =
      Reference.Tests.disk (spelling after) := by
    funext q
    cases q with
    | file dir name =>
      by_cases h : dir = "/p" ∧ name = "main.thor"
      · obtain ⟨rfl,rfl⟩ := h
        rfl
      · have diff : (dir,name) ≠ address written := by simpa [address,written] using h
        simp [applyDisk,Reference.Tests.disk,List.lookup,beq_eq_false_iff_ne.mpr diff,h]
    | binding p =>
      simp only [applyDisk,Reference.Tests.disk]
      split <;> first | rfl | contradiction
    | _ => rfl
  unfold revised ask Reference.Tests.request
  simp only [update]

def request := {ask before .vet with argv := ["vet","--apply"]}

-- It suffices to exhibit one later ordinary command. This does not
-- assume that the compiler returned the right answer, or executed at all.
theorem forbidden {env : Scope.Equipment} (more : Source)
    (ready : env host (Scope.profile host (prepared before .run).command))
    {cmd : Argv.Command} (parsed : Argv.parse request.argv = some cmd) (plan : Script) :
    ¬ Editing.Across (Reviewed.standard env more) request cmd [written] plan := by
  have entry : (prepared before .run).command.entry = cmd.entry := by
    have shape : (Argv.parse request.argv).map Argv.Command.entry =
        some (prepared before .run).command.entry := by decide +kernel
    rw [parsed] at shape
    exact (Option.some.inj shape).symm
  obtain ⟨f,x⟩ := full prior
  obtain ⟨g,y⟩ := full next
  have left := x.verdict (env := env) more (act := .run) (by simp) ready
  have right := y.verdict (env := env) more (act := .run) (by simp) ready
  intro across
  obtain ⟨b,got,equiv⟩ := across host ["run"] [] (prepared before .run).command _ _ rfl entry left
  change Reviewed.standard env more host (revised (ask before .run) [written]) = _ at got
  rw [disk,right] at got
  cases (Decision.valid.inj (Prod.mk.inj (Option.some.inj got)).2)
  have different : prints 6 7 ≠ prints 5 6 := by decide +kernel
  exact different (sameOutput x y plan equiv)

-- Even if every byte of this script is otherwise eligible and the
-- second invocation is stable, no successful compiler proof can justify it.
theorem excludes {t : Tools} {more : Source} {a : Attempt} {opts d c r log n}
    (ok : Correct (Reviewed.standard t.equipment more) t)
    (ready : t.equipment host (Scope.profile host (prepared before .run).command))
    (fair : Schedule.Fair a.choices)
    (admitted : Reviewed.standard t.equipment more a.platform request = some (opts,d))
    (parsed : Argv.parse request.argv = some c)
    (observedExit : Client.Exit t.processor a request r log n) :
    log.sourceWrites ≠ [written] := by
  intro same
  have policy := (ok.edits a request c opts d r log n fair admitted parsed observedExit).1
  rw [same] at policy
  obtain ⟨_,_,_,_,plan,_,_,_,across⟩ := policy (by simp)
  exact forbidden more ready parsed plan across

end Production.Standard.Packages.MetadataEdit

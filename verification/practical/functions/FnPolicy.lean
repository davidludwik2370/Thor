import FnGuards
import FnProject
import FnEntries

namespace Practical.CheckedFn.Policy
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Flow History Safety
set_option autoImplicit false

-- Every occurrence retains the file of its definition, including
-- operations inside a generic or callback reached from a different file.
open Source in
theorem perFile {active : List Frontend.Unit} {c : Argv.Command}
    {α : Type} {s : Rules α} {tree : Node α} {f : Wiring.Form} {x : Source.Occurrence}
    (connected : Wiring.Connects (FileRules.restrict active s) f tree)
    (used : Uses x tree) {a : Sequence} (fits : a.Fits) (i : Int) :
    Profile.select (Profile.fromFiles active c) x.atSource a i =
      Dialect.select x.source (c.has "--odin-compatible") (!c.flags.contains "-no-bounds-check")
        x.atSource a .item [i] := Profile.location (FileRules.anchored connected used) fits

-- Assertion removal has a separate switch from every mandatory guard.
theorem fixedBounds (fs : List Frontend.Unit) (c : Argv.Command) (p tmp a i) :
    Guards.indexed (Profile.fromFiles fs {c with flags := "-disable-assert"::c.flags}) p tmp a i =
      Guards.indexed (Profile.fromFiles fs c) p tmp a i := by
  simp [Guards.indexed,Profile.select,Profile.fromFiles,Argv.Command.has]

def test (mode : Profile.Mode) (h : Heap) (s : Program.Store) (copy : Bool) (fuel : Nat) (body : Cmd) :=
  mode.checked && validates h s copy fuel body

def asSource (h : Heap) (s : Program.Store) (copy : Bool) (body : Cmd) :
    Coverage.Source machine Unit := ⟨{p := plan h copy},fun _ => True,fun _ => beginAt h s body⟩

theorem checkedBody {m h s copy fuel body} (yes : test m h s copy fuel body) :
    m.checked ∧ Coverage.accept (asSource h s copy body) := by
  obtain ⟨checked,ok⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨checked,⟨(),trivial⟩,fun _ _ => Kernel.bounded (n := fuel) ?_⟩
  unfold Kernel.finite asSource
  dsimp only
  rw [Entries.sameTest]
  exact ok

theorem noUnchecked (fs : List Frontend.Unit) {c : Argv.Command}
    (off : "-no-bounds-check" ∈ c.flags) (h s copy fuel cmd) :
    test (Profile.fromFiles fs c) h s copy fuel cmd = false := by simp [test,Profile.fromFiles,off]

theorem demand (mode debug active need call) :
    Staging.schedule mode debug active need call = .omit ↔ active = false := by
  cases active
  · simp [Staging.schedule]
  · unfold Staging.schedule
    simp only [Bool.not_true,Bool.false_eq_true,ite_false]
    split <;> simp
    split <;> simp

theorem skipped (enabled : Bool) (command : Cmd) (i : Nat) (m : Profile.Mode)
    (off : m.assertions = false) (mode debug need call) :
    Guards.assertion m command i = .skip ∧
    Staging.schedule mode debug (enabled && m.assertions) need call = .omit :=
  ⟨Guards.elided off command i,(demand ..).mpr (by simp [off])⟩

end Practical.CheckedFn.Policy

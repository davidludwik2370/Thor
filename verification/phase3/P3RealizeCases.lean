import P3RealizeScalar
import P3HostBridgeTests
import P3PackageTests

namespace Production.Standard.Flow.Realize.Tests
open PartC
open ThorShipReads (run)
open Host.Tests (place x y emit heap done recurse running)
open Bridge.Tests (bad second fail)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

-- A private counter for source steps cannot be the evaluator's clock.
-- Otherwise the first loop frame already skips a visible effect.
def timed : Host.Process :=
  ⟨Unit,(),fun n _ => if n = 0 then .advance (some (emit x)) () else
     if n = 1 then .halt (.returned [x]) {heap.shared with external := x.bits}
     else .halt (.returned [y]) heap.shared⟩

def delayed := Host.Replay.job timed place

example : Host.eval delayed 5 0 delayed.initial = none ∧
    Host.eval delayed 6 0 delayed.initial = some (done x) := by decide +kernel

example : Host.result delayed = some (done x) := by
  rw [delayed,Host.Replay.sameResult]
  exact Host.Process.finished.mpr ⟨2,rfl⟩

example (n) : Host.Continues (Host.Replay.job (Bridge.Tests.trace recurse n) place) := by
  rw [Host.Replay.sameDivergence]
  exact (Host.Alignment.bothDiverge (Bridge.Tests.extra _ _)).mpr running

example (w n pages cont) :
    run w (Host.schedule [] (compile pages (.demand .value place (Bridge.Tests.trace fail n) cont))) =
      some (some (.rejects bad [])) := by
  have r : fail.process.result = some ⟨[],.trapped Bridge.Tests.inner "invalid index",heap.shared⟩ :=
    Host.Process.finished.mpr ⟨1,rfl⟩
  rw [compile,Host.schedule,Host.Replay.sameResult,Host.Alignment.exactResult
    (Bridge.Tests.extra fail n),r]
  rfl

example (w pages) : run w (Host.schedule [] (compile pages
    (.demand .value place timed Bridge.Tests.next))) = some (some (.rejects second [])) := by
  have r : timed.result = some (done x) := Host.Process.finished.mpr ⟨2,rfl⟩
  rw [compile,Host.schedule,Host.Replay.sameResult,r]
  rfl

example (w mode job later) : run w (early (.compute mode place job later)) = none := rfl
example (q k pages) : ¬ Covered pages (fun _ => none) (.ask q k) := by simp [Covered]
example (q k pages) :
    run (fun _ => none) (Host.schedule [] (compile pages (.ask q k))) = none := rfl
example (q) : run (fun _ => some .missing)
    (early (.ask q fun _ => .refuse bad [second])) = some (bad,[second]) := rfl

-- Select three actual files from the imported project. Stale page data
-- or a short count cannot authorize skipping the last package.
open Packages.Tests (w input terminates)
open RequestTests (host)
def edges := Packages.requests (Packages.context host input)
def pages := (Discovery.after w edges input.root 4).sources

example : (run w (graph pages input.root edges)).map (fun q =>
    (q.pending.isEmpty,q.sources.map ThorFrontDiscovery.Entry.key)) =
    some (true,[("/p","main.thor"),("/p/calc","math.thor"),("/p/leaf","base.thor")]) :=
  by decide +kernel

example : (run w (graph [] input.root edges)).isSome = false := by decide +kernel

example : ∃ q, Discovery.discover w edges input.root = some q ∧ q.sources = pages := by
  have eq : (run w (graph pages input.root edges)).map Physical.Walk.sources = some pages :=
    by decide +kernel
  obtain ⟨q,ran,src⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨q,faithful ran,src⟩

example (stdin) : Observed relation
    (ready Packages.Tests.graph.runtime.machine (Calls.Tests.root Packages.Tests.graph.code stdin) [])
    (.finite [Blocks.newline 21] (.returned []) (Blocks.Tests.initialHeap stdin).shared) :=
  finite _ _ (.inl (observed (terminates stdin)))

example : Choices.order (.advance (some (emit x)) ()) ≠
    Choices.order (.advance (some (emit y)) ()) := fun clash => by cases Choices.distinguish clash

example : Choices.order (.halt (.returned []) heap.shared) ≠
    Choices.order (.halt (.returned []) {heap.shared with external := [0]}) :=
  fun clash => by cases Choices.distinguish clash

end Production.Standard.Flow.Realize.Tests

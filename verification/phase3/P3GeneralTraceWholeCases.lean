import P3GeneralTraceRoundTrip
import P3GeneralTraceBorrow

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
set_option autoImplicit false

open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

def whole : Files := [("main.thor",include_str "fixtures/contract-surface-whole/main.thor")]
def full : Files := [("main.thor",include_str "fixtures/contract-surface-full/main.thor")]

-- Whether the callee returns xs or xs[:], only the original owner
-- may end its lifetime. The borrow does not add a cleanup charge.
def publication (fs : Files) : Option Bool := do
  let r ← examine fs
  let [_,call] := r.frames | none
  let [x] := call.frame.inputs | none
  let [(_,y)] := call.frame.outputs | none
  return fromInput x.path y && x.path.allocation.owner.isSome &&
    y.allocation.owner.isNone && y.allocation.size == x.path.allocation.size &&
    y.allocation.base == x.path.allocation.base &&
    !(fromInput x.path {y with epoch := none}) &&
    !(fromInput x.path {y with lineage := []}) &&
    !(fromInput x.path {y with allocation := x.path.allocation})

theorem wholeIsView :
    digest whole = some (printed ["23"],2,2,3) ∧
    digest full = some (printed ["23"],2,2,3) ∧
    publication whole = some true ∧ publication full = some true := by decide +kernel

-- Make the distinction between access authority and a live ticket
-- explicit even when the actual argument itself is a complete owner.
theorem frozenLocal (key : Slot) {t n} (x : Held (extent t n)) :
    let y := bindRef x key true
    register [.slice t n y] = skip ∧
    (route y).allocation.owner = (route x).allocation.owner ∧
    (route y).epoch = (route x).epoch ∧ (route y).allocation.mutable = false := by
  simp [register,location,route,bindRef,Located.capture,Authority.restrict]

theorem fullMayNotRelease {t} (x : Held t) (h : Heap) :
    Flow.endable h (route (asView x)).allocation = false := by
  simp [(sameRegion x).1,Flow.endable,Resolved.Core.Fixed.borrow]

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests

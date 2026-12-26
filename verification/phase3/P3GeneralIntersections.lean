import P3GeneralSurfaceCases

/- Compare a common finite observation where both source interpreters
   have an answer. A hit in one must not substitute for the other.
   The comparison checks the outcome, effects and shared state. It
   does not equate the sets of possible inputs or access histories. -/
namespace Production.Standard.General.Reference.Surface.Compare
open PartC Packages.Replay
open RequestTests (host)
open ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 120000000

def prior (fs : Files) := Extension.classify Extension.active
  (Physical.effective (ask fs .build)) host (input fs .build) 64

def earlier (fs : Files) : Option Flow.Answer := do
  match ← prior fs with
  | .earlier .calls =>
    let table ← Calls.recognize host (input fs .build)
    guard ((table.flatMap (fun f => f.2.errors)).isEmpty)
    let done ← Stage.replay 4000 (Stage.schedule table)
    guard (done.events.isEmpty && !Calls.Mapping.enabled done.code)
    let q ← Flow.enter (Calls.machine done.code) (Flow.initial [] [])
    Flow.finish 8000 q
  | .earlier .package =>
    return ⟨← trial fs 64 4000 8000,.returned [],Literal.initial⟩
  | _ => none

def fresh (fs : Files) :=
  confirm api requested host (input fs .build) 4000

def same (a b : Option Flow.Answer) :=
  decide (a = b) && a.isSome

theorem both {a b} :
    same a b ↔ ∃ out, a = some out ∧ b = some out := by
  cases a <;> cases b <;> simp [same,eq_comm]

def matchesBoth (fs : Files) :=
  modes.all (Tests.loaded fs) && same (earlier fs) (fresh fs)

theorem compared {fs} (ok : matchesBoth fs) :
    (∀ a ∈ modes, Tests.loaded fs a) ∧ ∃ out, earlier fs = some out ∧ fresh fs = some out := by
  simpa only [matchesBoth,Bool.and_eq_true,List.all_eq_true,both] using ok

def examples : List Files := [
  [("main.thor",include_str "fixtures/call-capture/main.thor")],
  [("main.thor",include_str "fixtures/field-lazy/main.thor")],
  [("main.thor",include_str "fixtures/field-order/main.thor")],
  [("main.thor",include_str "fixtures/field-type/main.thor")],
  [("main.thor",include_str "fixtures/keyed/main.thor")],
  [("main.thor",include_str "fixtures/member-const/main.thor")],
  [("main.thor",include_str "fixtures/member-count/main.thor")],
  [("main.thor",include_str "fixtures/member-powers/main.thor")],
  [("main.thor",include_str "fixtures/optional-all/main.thor")],
  [("main.thor",include_str "fixtures/optional-stop/main.thor")],
  [("main.thor",include_str "fixtures/optional-values/main.thor")],
  [("main.thor",include_str "fixtures/switch-ranges/main.thor")]]

theorem intersections : examples.all matchesBoth := by decide +kernel

-- Both readings must also agree on the effects of active callback
-- selection, on the place shared by overlapping views and on cleanup.
def additional : List Files := [
  [("main.thor",include_str "fixtures/copyview-shadow/main.thor")],
  [("main.thor",include_str "fixtures/grouped-place/main.thor")],
  [("main.thor",include_str "fixtures/optional/main.thor")],
  [("main.thor",include_str "fixtures/permissions/main.thor")],
  [("main.thor",include_str "fixtures/places/main.thor")],
  [("main.thor",include_str "fixtures/poly-active/main.thor")],
  [("main.thor",include_str "fixtures/poly-chain/main.thor")],
  [("main.thor",include_str "fixtures/subscripts/main.thor")]]

theorem moreIntersections : additional.all matchesBoth := by decide +kernel

theorem missed :
    same none none = false ∧
    same (some (Tests.printed ["4"])) none = false ∧
    same (some (Tests.printed ["4"])) (some (Tests.printed ["5"])) = false ∧
    same (some (Tests.printed []))
      (some {Tests.printed [] with result := .failed "stopped"}) = false := by
  decide +kernel

end Production.Standard.General.Reference.Surface.Compare

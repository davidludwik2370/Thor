import P3GeneralTraceOrigin
import P3GeneralPlaceTraffic
import P3GeneralBindOrigin

namespace Production.Standard.General.History.SourcePlace.Calls
open PartC Control Lifetime
set_option autoImplicit false

variable {α : Type} {t : Representation Ground}

def emit (a : Marked (Term α)) : Term α := .located a.via a.operation

def drop (x : Held t) (site : Site) (k : Term α) : Term α :=
  .located (route x) (.release site (route x).allocation k)

def move (x : Held t) (site : Site) (k : Window → Term α) : Term α :=
  .located (route x) (.transfer site (route x).allocation k)

-- Evaluate the annotated term on the actual control stack. In
-- particular a call frame or a suspended defer cannot change the row.
def entry (p : Project α) (h : Heap) (op : Term α) (fs : List (Control.Frame α))
    (n : Nat) : Option Row :=
  let q := config p h op fs n
  match Flow.first (m := p.machine) q with
  | .inl _ => none
  | .inr e => some (row (paths p) q e)

variable (p : Project α) (h : Heap) (x : Held t) (atUse : Site)
    (fs : List (Control.Frame α)) (n : Nat)

theorem reading (k : Value → Term α) :
    entry p h (emit (fetch x atUse k)) fs n =
      event p.machine h (fetch x atUse (fun raw => State.mk (k raw) fs n)) := rfl

theorem writing (v : Stored t) (k : Term α) :
    entry p h (emit (put x atUse v k)) fs n =
      event p.machine h (put x atUse v (State.mk k fs n)) := rfl

theorem releases (k : Term α) :
    let a := route x
    let r := Row.mk (some atUse) h (some (.release a.allocation))
      (retire h a.allocation.base) [a]
    entry p h (drop x atUse k) fs n = some r ∧
    ((Flow.passes h r.op ∧ Recorded.identified r) ↔ a.release h) := by
  refine ⟨rfl,?_⟩
  dsimp only
  rw [currentAt h x rfl,Flow.passesIff]
  simp [AccessPath.release,and_comm]

theorem moves (k : Window → Term α) :
    let a := route x
    let r := Row.mk (some atUse) h (some (.transfer a.allocation))
      (Flow.reissue h a.allocation.base (a.allocation.owner.getD 0)) [a]
    entry p h (move x atUse k) fs n = some r ∧
    ((Flow.passes h r.op ∧ Recorded.identified r) ↔ a.release h) := by
  refine ⟨rfl,?_⟩
  dsimp only
  rw [currentAt h x rfl,Flow.passesIff]
  simp [AccessPath.release,Vetting.legal,and_comm]

-- Operational permission and lexical evidence are independent. A
-- current physical read through an expired alias cannot qualify.
theorem expiredRead (k : Value → Term α) {r}
    (found : entry p h (emit (fetch x atUse k)) fs n = some r)
    (stale : ¬(route x).current h) : ¬Recorded.identified r := by
  rw [reading] at found
  cases found
  exact mt (currentAt h x rfl).mp stale

end Production.Standard.General.History.SourcePlace.Calls

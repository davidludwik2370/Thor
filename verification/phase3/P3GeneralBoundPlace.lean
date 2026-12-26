import P3GeneralLifetime
import P3FlowChecks

/- Preserve the source slot at the point where a typed operand is
   formed. A physical instruction cannot recover it: two reachable
   locals can be different aliases of exactly the same subview. -/
namespace Production.Standard.General.History.SourcePlace
open PartC Lifetime
set_option autoImplicit false

variable {t u : Representation Ground}

structure Held (t : Representation Ground) where
  place : Located t
  ticket : Nat
  through : List Slot

def route (x : Held t) : AccessPath :=
  ⟨x.place.home,x.place.route,x.place.capture.region,some x.ticket,x.through⟩

-- At the declaration use the allocation's own ticket. The authority
-- check may reject a stale owner. It cannot stamp it with a new ticket.
def acquire (h : Heap) (key : Callee) (persistent : Bool) (entry : Nat)
    (cell : Cell t) (access : Authority) : Option (Held t) := do
  let ticket ← cell.region.owner
  guard (Flow.endable h cell.region)
  return ⟨⟨slot key persistent entry,[],cell,access⟩,ticket,[]⟩

theorem acquired {h key persistent entry cell access} {x : Held t}
    (done : acquire h key persistent entry cell access = some x) :
    (route x).localSlot = slot key persistent entry ∧
    (route x).epoch = cell.region.owner ∧ (route x).current h ∧
    Authority.CanEnd h cell.region := by
  obtain ⟨ticket,found,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,held,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have full : Authority.CanEnd h cell.region := by
    simpa [guard,failure,Flow.endableIff] using held
  obtain ⟨n,eq,owns⟩ := full.1.2.2.1
  rw [found] at eq
  cases eq
  refine ⟨rfl,found.symm,?_,full⟩
  change h.shared.owners.lookup (Production.origin cell.region.base) = some ticket
  have base : Production.origin cell.region.base = cell.region.base := by
    simp [Production.origin,← full.1.1]
  rw [base,owns]

-- Select the visible binding first. A shadowing entry of another
-- type must never allow lookup to fall through to an outer frame.
abbrev Homes := Lexical Slot
abbrev Values (t : Representation Ground) := List (Slot × Held t)

def find (env : Homes) (values : Values t) (name : String) : Option (Held t) := do
  let key ← nearest env name
  let x ← values.lookup key
  guard (x.place.home = key)
  return x

theorem selected {env values name} {x : Held t} (hit : find env values name = some x) :
    nearest env name = some (route x).localSlot ∧
    values.lookup (route x).localSlot = some x := by
  obtain ⟨key,first,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨y,bound,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,same,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  simp [guard,failure] at same
  subst key
  exact ⟨first,bound⟩

def project (x : Held t) (key : Slot) (suffix : Route) (offset : Nat)
    (child : Representation Ground) (write : Bool) : Option (Held child) := do
  guard (.backing ∉ suffix)
  let sub ← x.place.capture.project child offset write
  let place := Located.mk key (x.place.route ++ suffix) sub x.place.authority
  return ⟨place,x.ticket,x.place.home::x.through⟩

theorem inlineView {x : Held t} {key suffix offset write} {y : Held u}
    (ok : project x key suffix offset u write = some y) :
    Projection.backing ∉ suffix ∧ (route y).localSlot = key ∧
    (route y).path = (route x).path ++ suffix ∧
    (route y).lineage = (route x).localSlot :: (route x).lineage ∧
    (route y).epoch = (route x).epoch ∧
    (route y).allocation.owner = none ∧
    (∀ h, (route y).current h ↔ (route x).current h) ∧
    ((route y).allocation.mutable → (route x).allocation.mutable) := by
  obtain ⟨_,plain,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sub,part,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  obtain ⟨same,readonly,_,wr,_⟩ := Cell.path part
  refine ⟨by simpa [guard,failure] using plain,rfl,rfl,rfl,rfl,readonly,?_,?_⟩
  · intro h
    have base : Production.origin sub.region.base = Production.origin x.place.capture.region.base := by
      simp [Production.origin,same.1,same.2]
    change (h.shared.owners.lookup (Production.origin sub.region.base) = some x.ticket) ↔ _
    rw [base]
    rfl
  · change (_ && sub.region.mutable) = true → x.place.capture.region.mutable = true
    rw [wr]
    simp

end Production.Standard.General.History.SourcePlace

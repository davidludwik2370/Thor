import P3GeneralInlineStorage
import P3GeneralTraceBorrow

namespace Production.Standard.General.History.SourcePlace.Inline
open PartC Lifetime Control
set_option autoImplicit false

-- The location returned by an expression keeps the declaration shape
-- as well as the physical address selected at this particular visit.
structure Location where
  form : Form
  value : Held form.format.repr

def Location.origin (x : Location) := route x.value

-- Resolve the name before looking up its type. The caller cannot
-- reinterpret an earlier slot with a different, same-size layout.
def localAt (env : Homes) (values : List (Slot × Location)) (name : String) : Option Location := do
  let key ← nearest env name
  let x ← values.lookup key
  guard (x.origin.localSlot = key)
  return x

-- The route changes on a projection, the name and lineage do not.
-- Taking a pointer or passing a value through another binding is a
-- separate step. A member lookup cannot itself cross a backing edge.
def Location.child (x : Location) (which : Selector) : Option Location := do
  let d ← select x.form which
  let v ← project x.value x.value.place.home [d.path] d.offset d.child.format.repr true
  return ⟨d.child,{v with through := x.value.through}⟩

def descend (x : Location) (steps : List Selector) :=
  steps.foldlM Location.child x

-- Storing &x and forwarding an existing pointer both preserve the
-- chosen location. A pointer to the entire cell also lacks the ticket
-- needed for a release. Locking the pointer variable itself is distinct
-- from a restriction on writes to its target.
def Location.address (x : Location) (dst : Slot) : Option Location := do
  guard x.origin.allocation.mutable
  let view := Calls.Replay.asView x.value
  return ⟨x.form,Calls.bindRef view dst false⟩

theorem chosen {env cells name x} (ok : localAt env cells name = some x) :
    nearest env name = some x.origin.localSlot ∧ cells.lookup x.origin.localSlot = some x := by
  obtain ⟨key,visible,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨y,hit,next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,same,e⟩ := Option.bind_eq_some_iff.mp next
  cases e
  simp [guard,failure] at same
  rw [same]
  exact ⟨visible,hit⟩

-- The child may have a stricter write permission. Its interval is
-- still relative to this exact parent and cannot exceed it.
theorem inside {x y : Location} {which} (hit : x.child which = some y) :
    ∃ d, select x.form which = some d ∧ y.form = d.child ∧
    y.origin.path = x.origin.path ++ [d.path] ∧
    y.origin.allocation.base.offset = x.origin.allocation.base.offset + d.offset ∧
    d.offset + y.origin.allocation.size ≤ x.origin.allocation.size ∧
    y.origin.allocation.owner = none ∧ y.origin.epoch = x.origin.epoch ∧
    y.origin.localSlot = x.origin.localSlot ∧ y.origin.lineage = x.origin.lineage ∧
    (∀ h, y.origin.current h ↔ x.origin.current h) := by
  obtain ⟨d,selectedPart,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨v,sub,e⟩ := Option.bind_eq_some_iff.mp rest
  cases e
  obtain ⟨_,home,path,_,epoch,none,current,_⟩ := inlineView sub
  refine ⟨d,selectedPart,rfl,path,?_,?_,none,epoch,home,rfl,current⟩
  all_goals
    unfold project at sub
    obtain ⟨_,_,make⟩ := Option.bind_eq_some_iff.mp sub
    obtain ⟨cell,part,eq⟩ := Option.bind_eq_some_iff.mp make
    cases eq
    obtain ⟨_,_,offset,_,size⟩ := Cell.path part
  · exact offset
  · change d.offset + cell.region.size ≤ x.value.place.capture.region.size
    rwa [cell.size,x.value.place.capture.size]

-- Neither aliasing nor reassignment can re-stamp a path with the
-- current generation of a reused slot.
theorem captured {x y : Location} {dst} (ok : x.address dst = some y) :
    x.origin.allocation.mutable ∧ y.form = x.form ∧
    y.origin.localSlot = dst ∧ y.origin.lineage = x.origin.localSlot :: x.origin.lineage ∧
    y.origin.path = x.origin.path ∧ y.origin.allocation.owner = none ∧
    y.origin.allocation.base = x.origin.allocation.base ∧
    y.origin.allocation.size = x.origin.allocation.size ∧
    y.origin.epoch = x.origin.epoch ∧
    (∀ h, y.origin.current h ↔ x.origin.current h) := by
  obtain ⟨_,wr,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases rest
  simp [guard,failure] at wr
  exact ⟨wr,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩

theorem chain (x : Location) (xs ys) :
    descend x (xs ++ ys) = (descend x xs).bind (fun y => descend y ys) := by
  simp [descend,List.foldlM_append]

theorem follows {x y : Location} {xs} (ok : descend x xs = some y) :
    y.origin.localSlot = x.origin.localSlot ∧ y.origin.lineage = x.origin.lineage ∧
    y.origin.epoch = x.origin.epoch ∧ (∀ h, y.origin.current h ↔ x.origin.current h) := by
  induction xs generalizing x with
  | nil => cases ok; exact ⟨rfl,rfl,rfl,fun _ => Iff.rfl⟩
  | cons step rest ih =>
    obtain ⟨z,first,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,_,_,_,_,_,epoch,key,ancestry,stamp⟩ := inside first
    obtain ⟨home,lineage,old,now⟩ := ih more
    exact ⟨home.trans key,lineage.trans ancestry,old.trans epoch,fun h => (now h).trans (stamp h)⟩

-- The marked action used by the ordinary control machine records the
-- same location on reads and writes, even after a return or defer.
variable {α : Type} (p : Control.Project α) (h : Heap) (x : Location)
  (site : Site) (fs : List (Control.Frame α)) (n : Nat)

theorem access (k : Value → Term α) :
    ∃ r, Calls.entry p h (Calls.emit (fetch x.value site k)) fs n = some r ∧
      r.site = some site ∧ r.after = h ∧ r.routes = [x.origin] ∧
      ((Flow.passes h r.op ∧ Recorded.identified r) ↔
        x.origin.current h ∧ x.value.place.cell.region.present h.shared) := by
  simp only [Calls.reading]
  exact readAt _ _ _ _ _

theorem update (v : Stored x.form.format.repr) (k : Term α) :
    ∃ r, Calls.entry p h (Calls.emit (put x.value site v k)) fs n = some r ∧
      r.site = some site ∧ r.routes = [x.origin] ∧
      ((Flow.passes h r.op ∧ Recorded.identified r) ↔
        x.origin.current h ∧ x.value.place.accessible ∧
          Vetting.legal h (.write x.value.place.cell.region 0 x.form.format.repr.width)) := by
  simp only [Calls.writing]
  exact writeAt _ _ _ _ _ _

theorem borrowed {y : Location} {dst} (ok : x.address dst = some y) :
    ¬y.origin.release h := by
  obtain ⟨_,_,_,_,_,none,_⟩ := captured ok
  intro done
  obtain ⟨_,ticket,_⟩ := done.2.1.2.2.1
  rw [none] at ticket
  contradiction

theorem noRefresh {dst steps} {mid last : Location}
    (path : descend x steps = some mid) (given : mid.address dst = some last)
    (k : Value → Term α) {r}
    (hit : Calls.entry p h (Calls.emit (fetch last.value site k)) fs n = some r)
    (expiredRoot : ¬x.origin.current h) : ¬Recorded.identified r := by
  apply Calls.expiredRead p h _ site fs n k hit
  obtain ⟨_,_,_,_,_,_,_,_,_,fresh⟩ := captured given
  exact fun now => expiredRoot (((follows path).2.2.2 h).mp ((fresh h).mp now))

end Production.Standard.General.History.SourcePlace.Inline

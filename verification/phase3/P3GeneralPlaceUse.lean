import P3GeneralSourceEquations
import P3GeneralInlineAddress

/- An inline place denotes a location, not the bytes last seen at that
   location. The same rule applies at an Odin/Thor operand boundary.
   Map entries use the keyed operation, never an inline address. -/
namespace Production.Standard.General.Source.PlaceUse
open PartC Control History.SourcePlace History.SourcePlace.Inline
set_option autoImplicit false
open scoped Classical

-- Other values in the activation do not need an inline representation.
abbrev Data (α : Type) := Location ⊕ α
variable {α : Type}

def writable (x : Location) :=
  (x.value.place.authority x.value.place.route).isNone

-- Select once, then check the actual activation and representation.
-- An unsuitable inner binding cannot expose a suitable outer binding.
noncomputable def current (env : Resolved.Env (Data α)) (d : NameRules.Cell) : Option Location := do
  let (key,.inl x) ← env.find? (fun pair => pair.1.declared == d.key) | none
  guard (x.origin.localSlot = key ∧ d.type = x.form.format.repr.source ∧
    d.writable = writable x)
  return x

variable {env : Resolved.Env (Data α)} {d : NameRules.Cell} {x : Location}

theorem selected (hit : current env d = some x) :
    Resolved.read env d.key = some (.inl x) ∧
    x.origin.localSlot.declared = d.key ∧ d.type = x.form.format.repr.source ∧
    (d.writable = true ↔ x.value.place.accessible) := by
  unfold current at hit
  obtain ⟨⟨key,a⟩,first,hit⟩ := Option.bind_eq_some_iff.mp hit
  cases a with
  | inr => contradiction
  | inl loc =>
    obtain ⟨_,ok,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    simp [guard,failure] at ok
    have same := List.find?_some first
    refine ⟨by simp [Resolved.read,first],?_,ok.2.1,?_⟩
    · rw [ok.1]
      exact beq_iff_eq.mp same
    · rw [ok.2.2]
      simp [writable,Located.accessible]

-- Restrict the general name equation to the active inline binding.
-- Other storage classes (including keyed entries) have separate rules.
noncomputable def localCell (cells : Occurrence → Option NameRules.Cell)
    (env : Resolved.Env (Data α)) (o : Occurrence) :=
  (cells o).filter fun d => (current env d).isSome

noncomputable def binding (cells : Occurrence → Option NameRules.Cell)
    (env : Resolved.Env (Data α)) :=
  Equations.storage (localCell cells env) env

theorem absent {cells : Occurrence → Option NameRules.Cell} {o}
    (atDecl : cells o = some d) (gap : current env d = none) (ty addr wr) :
    binding cells env (.inherited .lookup) o [] [(ty,.place addr wr)] [] = none := by
  simp [binding,Equations.storage,localCell,atDecl,gap]

-- The name equation returns this same place, with no intervening load.
theorem captured {o : Occurrence} {p answers names word ins out}
    {f : Fragment (Data α)} {cells : Occurrence → Option NameRules.Cell} {cmd}
    (owner : Mixed.route cmd o = some (.inherited .lookup))
    (atDecl : cells o = some d)
    (binds : NameRules.stored p answers names o.atSource word d env ins out f)
    (hit : current env d = some x) :
    Equations.agrees cmd (binding cells env) o ins out f ∧
    f.operation [] = values [.inl x] ∧
    out = [(x.form.format.repr.source,.place d.addressable (writable x))] := by
  have here : localCell cells env o = some d := by simp [localCell,atDecl,hit]
  refine ⟨Equations.stored owner here binds,?_⟩
  obtain ⟨_,_,rfl,v,found,eq⟩ := binds
  obtain ⟨read,_,ty,wr⟩ := selected hit
  cases Option.some.inj (found.symm.trans read)
  have bit : d.writable = writable x := Bool.eq_iff_iff.mpr
    (by simpa [writable,Located.accessible] using wr)
  rw [ty,bit,← eq.2]
  exact ⟨rfl,rfl⟩

-- These are uses of the captured operand. Dynamic legality is judged
-- later in the heap reached after preceding effects, including the RHS.
inductive Need where
  | read | write | mutableAddress

noncomputable def permits (pack : Wiring.Pack) (x : Location) (want : Need) : Bool :=
  match pack with
  | [(t,.place addr wr)] =>
    decide (t = x.form.format.repr.source) && wr == writable x &&
      match want with
      | .read => true
      | .write => wr
      | .mutableAddress => addr && wr
  | _ => false

noncomputable def address (pack : Wiring.Pack) (x : Location) (dst : Slot) : Option Location := do
  guard (permits pack x .mutableAddress)
  x.address dst

noncomputable def load (pack : Wiring.Pack) (x : Location) (atUse : Site) (k : Value → Term α) :=
  if permits pack x .read then some (Calls.emit (fetch x.value atUse k)) else none

noncomputable def store (pack : Wiring.Pack) (x : Location) (atUse : Site)
    (v : Stored x.form.format.repr) (k : Term α) :=
  if permits pack x .write then some (Calls.emit (put x.value atUse v k)) else none

theorem uses {addr : Bool} (hit : current env d = some x) (kind : d.addressable = addr) :
    let pack : Wiring.Pack := [(d.type,.place d.addressable d.writable)]
    permits pack x .read = true ∧
    permits pack x .write = d.writable ∧
    permits pack x .mutableAddress = (addr && d.writable) := by
  obtain ⟨_,_,ty,can⟩ := selected hit
  have bit : d.writable = writable x := Bool.eq_iff_iff.mpr
    (by simpa [writable,Located.accessible] using can)
  simp [permits,ty,bit,kind]

variable {pack : Wiring.Pack} {site : Site} {code : Term α}

-- These properties hold in every heap at the moment of the action.
-- Capturing the place itself confers no future liveness guarantee.
theorem readAt {k} (ok : load pack x site k = some code) (p : Project α)
    (h : Heap) (fs : List (Frame α)) (n : Nat) :
    ∃ r, Calls.entry p h code fs n = some r ∧ r.site = some site ∧
      r.after = h ∧ r.routes = [x.origin] ∧
      ((Flow.passes h r.op ∧ History.Recorded.identified r) ↔
        x.origin.current h ∧ x.value.place.cell.region.present h.shared) := by
  unfold load at ok
  split at ok
  · cases ok
    exact Inline.access p h x site fs n k
  · contradiction

theorem writeAt {v k} (ok : store pack x site v k = some code) (p : Project α)
    (h : Heap) (fs : List (Frame α)) (n : Nat) :
    ∃ r, Calls.entry p h code fs n = some r ∧ r.site = some site ∧
      r.routes = [x.origin] ∧
      ((Flow.passes h r.op ∧ History.Recorded.identified r) ↔
        x.origin.current h ∧ x.value.place.accessible ∧
          Vetting.legal h (.write x.value.place.cell.region 0 x.form.format.repr.width)) := by
  unfold store at ok
  split at ok
  · cases ok
    exact Inline.update p h x site fs n v k
  · contradiction

theorem pointed {dst y} (ok : address pack x dst = some y) (h : Heap) :
    pack = [(x.form.format.repr.source,.place true true)] ∧
    y.origin.allocation.base = x.origin.allocation.base ∧
    y.origin.epoch = x.origin.epoch ∧ (y.origin.current h ↔ x.origin.current h) ∧
    ¬y.origin.release h := by
  obtain ⟨_,can,step⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,base,_,epoch,same⟩ := Inline.captured step
  refine ⟨?_,base,epoch,same h,Inline.borrowed h x step⟩
  simp [guard,failure] at can
  unfold permits at can
  split at can
  · simp at can
    rw [can.1.1,can.2.1,can.2.2]
  · contradiction

end Production.Standard.General.Source.PlaceUse

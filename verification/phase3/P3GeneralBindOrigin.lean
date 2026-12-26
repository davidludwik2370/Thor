import P3GeneralBoundPlace

namespace Production.Standard.General.History.SourcePlace.Calls
open PartC Control Lifetime Linking
set_option autoImplicit false

variable {t : Representation Ground}

-- This is the referent of a slice argument. The by-value parameter
-- binding itself is a different cell. Passing does not project an
-- interior view or issue a new owner.
def bindRef (x : Held t) (name : Slot) (locked : Bool) : Held t :=
  let old := x.place
  let allow := if locked then (fun _ => some name.declared.1) else old.authority
  ⟨⟨name,old.route,old.capture,allow⟩,x.ticket,old.home::x.through⟩

theorem origin (x : Held t) (name locked) :
    let before := route x
    let after := route (bindRef x name locked)
    after.localSlot = name ∧ after.path = before.path ∧
    after.epoch = before.epoch ∧ after.lineage = before.localSlot :: before.lineage ∧
    after.allocation.base = before.allocation.base ∧
    after.allocation.size = before.allocation.size ∧
    after.allocation.owner = before.allocation.owner ∧
    (∀ h, after.current h ↔ before.current h) ∧
    (after.allocation.mutable ↔ locked = false ∧ before.allocation.mutable) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => Iff.rfl,?_⟩
  cases locked <;> simp [route,bindRef,Located.capture,Authority.restrict]

theorem earlier {x : Held t} {other} (old : (route x).descends other) (key frozen) :
    (route (bindRef x key frozen)).descends other := by
  exact Or.inr (List.mem_cons.mpr (by simpa [AccessPath.descends,route,eq_comm] using old))

-- The same shape is available to static type resolution even when
-- two different source types happen to use the same number of bytes.
def extent (elem : Representation Ground) (count : Nat) : Representation Ground :=
  ⟨.fixed count elem.source,elem.name ++ "[]",count * elem.width⟩

def wordInt : Representation Ground := ⟨.native "int","int",8⟩
def boolean : Representation Ground := ⟨.native "bool","bool",1⟩

inductive Datum where
  | item (x : Held wordInt)
  | truth (x : Held boolean)
  | int (i : Int)
  | flag (v : Bool)
  | slice (elem : Representation Ground) (count : Nat) (x : Held (extent elem count))

def typeOf : Datum → Ground
  | .item _ => .pointer false wordInt.source
  | .truth _ => .pointer false boolean.source
  | .int _ => .native "int"
  | .flag _ => .native "bool"
  | .slice t _ _ => .slice t.source

def rebind (s : Slot) (locked : Bool) : Datum → Datum
  | .item x => .item (bindRef x s locked)
  | .truth x => .truth (bindRef x s locked)
  | .slice t n x => .slice t n (bindRef x s locked)
  | x => x

def location : Datum → Option AccessPath
  | .slice _ _ x => some (route x)
  | _ => none

abbrev Local := Input Datum Ground

def formal (x : Local) : Datum :=
  rebind x.storage (x.formal.param.permission == .readOnly) x.value

theorem unchangedType (x : Local) : typeOf (formal x) = typeOf x.value := by
  unfold formal
  cases x.value <;> rfl

theorem substituted {h : Head Ground} {args n locals x}
    (frame : h.enter args n = some locals) (present : (x : Local) ∈ locals)
    {a} (held : location (formal x) = some a) :
    a.localSlot = slot (x.formal.binder,h.key.2) false n ∧
    ∃ b, location x.value = some b ∧ a.descends b.localSlot ∧
      a.allocation.base = b.allocation.base ∧ a.epoch = b.epoch ∧
      (a.allocation.mutable ↔ x.formal.param.permission ≠ .readOnly ∧ b.allocation.mutable) := by
  unfold formal at held
  cases v : x.value <;> rw [v] at held <;> try contradiction
  case slice t length value =>
    cases held
    refine ⟨(passed frame).2.2 _ present,route value,rfl,Or.inr (List.mem_cons_self ..),rfl,rfl,?_⟩
    simpa using (origin value x.storage
      (x.formal.param.permission == .readOnly)).2.2.2.2.2.2.2.2

end Production.Standard.General.History.SourcePlace.Calls

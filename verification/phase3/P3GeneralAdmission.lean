import P3GeneralFoldRoute

namespace Production.Standard.General.Source.Sequence.Fold.Incoming
open PartC Application Application.Callable Lifetime
set_option autoImplicit false

-- Facts local to the converted operand. Layout comes from the target
-- type. The caller supplies the existing access paths and authority,
-- including their original epochs. Neither may inspect the callee.
structure Backing where
  position : List Nat
  -- Route within this converted argument. Passing record.field removes
  -- the field prefix from the permission lookup, but not from the
  -- caller's path or the owner generation used for liveness.
  relative : Route
  path : AccessPath

structure Embedded where
  signature : Signature Ground
  raw : Value

structure Parts where
  grants : General.Authority
  slices : Route → Prop
  backing : Backing → Prop
  callbacks : Embedded → Prop
  -- Relative to the operand. Two equally shaped sibling fields may
  -- have different origins, authority and independent lifetimes.
  inventory : String × Contracts.Shape → Option (AccessPath × List AccessPath × List Window)

-- Target facts about ONE converted operand. Field identities, active
-- variants and logical lengths are read from its type and current value.
-- `elements` enumerates available initialized elements only. An absent
-- or stale backing exposes no elements. Its header remains a slice.
-- `stored` is one native edge for opaque containers and indirection.
-- It receives neither the formal parameter nor the called procedure.
structure Image where
  field : Route → Nat → Site
  variant : Route → Option Nat
  elements : Route → Nat
  payload : Route → Value
  stored : Route → Ground → Route → Ground → Prop

-- Least closure of typed projections. A derivation records one finite
-- path, even for recursive layouts. No user allocation is read or copied
-- by the definition. An inactive variant and spare capacity add no path.
inductive Part (types : Layouts) (image : Image) (root : Ground) : Route → Ground → Prop where
  | here : Part types image root [] root
  | named {r k t} : Part types image root r (.declared k) → types k = some t →
      Part types image root r t
  | field {r tag fs name t} {i : Nat} : Part types image root r (.aggregate tag fs) →
      (tag = "struct" ∨ (tag = "union" ∧ image.variant r = some i)) →
      fs[i]? = some (name,t) → Part types image root (r ++ [.field (image.field r i)]) t
  | item {r n t i} : Part types image root r (.fixed n t) → i < n →
      Part types image root (r ++ [.item i]) t
  | boundedItem {r n t i} : Part types image root r (bounded n t) →
      i < image.elements r → i < n → Part types image root (r ++ [.item i]) t
  | row {r t i} : Part types image root r (.slice t) →
      i < image.elements r → Part types image root (r ++ [.backing,.item i]) t
  | dynamic {r t i} : Part types image root r (.dynamic t) →
      i < image.elements r → Part types image root (r ++ [.backing,.item i]) t
  | native {r t path u} : Part types image root r t →
      (match t with
        | .map .. | .set .. | .pointer .. | .native .. => True
        | _ => False) →
      image.stored r t path u → path ≠ [] → Part types image root (r ++ path) u

def exactParts (types : Layouts) (image : Image) (t : Ground) (x : Parts) :=
  (∀ path, x.slices path ↔
    ∃ r item, Part types image t r (.slice item) ∧ path = r ++ [.backing]) ∧
  ∀ e, x.callbacks e ↔ ∃ r fn cc args results,
    Part types image t r (.callable fn cc args results) ∧
    e = ⟨⟨fn,cc,args,results⟩,image.payload r⟩

theorem included {ts m t x path fn cc args results}
    (shape : exactParts ts m t x) (there : Part ts m t path (.callable fn cc args results)) :
    x.callbacks ⟨⟨fn,cc,args,results⟩,m.payload path⟩ :=
  (shape.2 _).mpr ⟨_,_,_,_,_,there,rfl⟩

theorem exposed {ts m t x path elem}
    (shape : exactParts ts m t x) (there : Part ts m t path (.slice elem)) :
    x.slices (path ++ [.backing]) := (shape.1 _).mpr ⟨_,_,there,rfl⟩

-- These sets are determined before body checking. In particular a
-- malformed callback payload cannot be dropped to meet its contract.
theorem inhabits (ts m t) (base : Parts) :
    ∃ x, exactParts ts m t x ∧ x.grants = base.grants ∧ x.backing = base.backing ∧
      x.inventory = base.inventory :=
  ⟨{base with
    slices := fun path => ∃ r item, Part ts m t r (.slice item) ∧ path = r ++ [.backing]
    callbacks := fun e => ∃ r fn cc args results,
      Part ts m t r (.callable fn cc args results) ∧ e = ⟨⟨fn,cc,args,results⟩,m.payload r⟩},
    ⟨fun _ => Iff.rfl,fun _ => Iff.rfl⟩,rfl,rfl,rfl⟩

-- The inherited value interpretation describes a *single* value,
-- independent of the other actuals, the body and the selected command.
-- See the definition of operand layout in the reference.
structure Layout where
  types : Layouts
  representation : Ground → Representation Ground
  faithful : ∀ t, (representation t).source = t
  image : Shared → Ground → Value → Image
  represents : Shared → Ground → Value → Parts → Prop
  callback : Option Callee → Value

def compatible (p : Functions.Program) (expected : Signature Ground) : Option Callee → Prop
  | none => True
  | some k => ∃ actual, p.head k = some actual ∧ actual.key = k ∧
      ParameterUse.Fits p.permissions expected actual

def target (l : Layout) (p : Functions.Program) (item : Embedded) :=
  ∃ key, item.raw = l.callback key ∧ compatible p item.signature key

def width (t : Ground) (r : Representation Ground) (v : Value) :=
  -- The model stores the payload of literals and caller locations,
  -- rather than a native pointer and its length.
  match t with
  | .native name => Fold.atom name = some Storage.literal ∨ name = "caller_location" ∨ v.bits.length = r.width
  | _ => v.bits.length = r.width

-- A direct procedure value has a specified encoding, even at nil.
-- A malformed encoded value is not an additional way to supply nil.
def encoded (l : Layout) (p : Functions.Program) (s : Shared) (t : Ground)
    (v : Value) (x : Parts) : Prop :=
  Scope.bytes v.bits ∧
  (match t with
   | .callable fn cc args rs =>
       target l p ⟨⟨fn,cc,args,rs⟩,v⟩ ∧ v.references = [] ∧
         (∀ path, ¬x.slices path) ∧ (∀ item, ¬x.callbacks item) ∧
         (∀ shape, x.inventory shape = none)
   | _ =>
       v.ty = (l.representation t).name ∧ width t (l.representation t) v ∧
         l.represents s t v x ∧ exactParts l.types (l.image s t v) t x) ∧
  ∀ item, x.callbacks item → target l p item

-- Reachability alone does not give the width of a view or its ticket.
-- Every immediate reference has an origin. Deeper views identified by
-- the type layout must project the same reference in the same heap.
def located (heap : Heap) (v : Value) (x : Parts) :=
  (∀ j off r, v.references[j]? = some (off,r) →
    ∃ b, x.backing b ∧ b.position = [0,j] ∧ b.path.allocation.base = r) ∧
  ∀ b, x.backing b → Safety.At heap [v] b.position b.path.allocation.base

def live (b : Functions.Body) (q : Flow.Config b.machine) (inspected : Prop) (a : AccessPath) :=
  (a.current q.1 ∧ a.allocation.present q.1.shared) ∨
  (inspected ∧ Functions.untouched b q a.allocation.base)

def permits (x : Parts) (a : Backing) : Prop :=
  x.slices a.relative → x.grants a.relative = none → a.path.allocation.mutable

def access (facts : ParameterUse.Facts) (k : Callee) (f : Linking.Formal Ground)
    (b : Functions.Body) (q : Flow.Config b.machine) (x : Parts) :=
  (∀ elem, f.param.type = .slice elem → x.slices [.backing]) ∧
  (∀ route, x.slices route →
    ParameterUse.permitted facts k f route (x.grants route = none)) ∧
  ∀ a, x.backing a →
    live b q (facts.inspected k f.binder) a.path ∧
    permits x a

theorem window {facts k f b q x a}
    (admitted : access facts k f b q x) (item : x.backing a)
    (slice : x.slices a.relative) (write : x.grants a.relative = none) :
    a.path.allocation.mutable :=
  (admitted.2.2 a item).2 slice write

theorem projectedAuthority {x : Parts} {a : Backing} {caller : General.Authority} {base : Route}
    (projection : x.grants = caller.below base) (slice : x.slices a.relative) :
    permits x a ↔ (caller (base ++ a.relative) = none → a.path.allocation.mutable) := by
  simp [permits,slice,projection,Authority.below]

def argument (l : Layout) (p : Functions.Program) (h : Header) (b : Functions.Body)
    (q : Flow.Config b.machine) (f : Linking.Formal Ground) (v : Value) (x : Parts) :=
  encoded l p q.1.shared f.param.type v x ∧ located q.1 v x ∧
    access p.permissions h.key f b q x

-- Quantify independently over each post-conversion argument. The
-- same caller heap is shared across slots. No pairwise separation
-- is imposed by ordinary value passing.
def arguments (l : Layout) (p : Functions.Program) (h : Header) (b : Functions.Body)
    (q : Flow.Config b.machine) (vs : List Value) (xs : List Parts) :=
  h.inputs.length = vs.length ∧ vs.length = xs.length ∧
  ∀ (i : Nat) f v x, h.inputs[i]? = some f → vs[i]? = some v → xs[i]? = some x →
    argument l p h b q f v x

theorem readRequiresLive {b q inspected a xs t e w}
    (ready : live b q inspected a) (ran : Safety.Recorded b.labels q xs t)
    (step : Flow.Tried b.machine t e) (touch : History.accessed e.access = some w)
    (alias : sameAllocation w.base a.allocation.base) :
    a.current q.1 ∧ a.allocation.present q.1.shared :=
  ready.resolve_right (fun only => only.2 xs t ran e step w touch alias)

theorem activeCallback {l p s fn cc args rs v parts}
    (ready : encoded l p s (.callable fn cc args rs) v parts) :
    v = l.callback none ∨ ∃ k h, v = l.callback (some k) ∧ p.head k = some h ∧
      h.key = k ∧ ParameterUse.Fits p.permissions ⟨fn,cc,args,rs⟩ h := by
  obtain ⟨_|k,same,ok⟩ := ready.2.1.1
  · exact .inl same
  · obtain ⟨h,hit,key,read⟩ := ok
    exact .inr ⟨k,h,same,hit,key,read⟩

end Production.Standard.General.Source.Sequence.Fold.Incoming



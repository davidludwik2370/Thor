import P3GeneralKeyOps
import P3GeneralLifetime
import P3GatherProofs

/- Source rules for resolved comprehensions. A declaration's identity
   is part of the type even when two element representations have the
   same width. These rules apply after ordinary coercions, before any
   choice of native bucket layout or representation of the result. -/
namespace Production.Standard.General.Gather
open PartC
set_option autoImplicit false

abbrev Layout := Representation Ground

-- The epoch of a referenced allocation belongs to the source value.
-- Index it by the offset of the reference, not by the identity of an
-- inline copy. It is never reconstructed from the heap at insertion.
structure Element (t : Layout) where
  stored : Stored t
  epoch : Nat → Option Nat

variable {t k v : Layout}

def Element.copy (x : Element t) : Element t :=
  {x with stored.authority := x.stored.authority.copy}

def Element.current (x : Element t) (h : Heap) (offset : Nat) : Prop :=
  ∃ r, (offset,r) ∈ x.stored.contents.raw.references ∧
    live h.shared r ∧ h.shared.owners.lookup (Production.origin r) = x.epoch offset

theorem copyLaw (x : Element t) :
    x.copy.copy = x.copy ∧
    x.copy.stored.contents = x.stored.contents ∧
    (∀ h i, x.copy.current h i ↔ x.current h i) ∧
    (∀ xs, Projection.backing ∉ xs → x.copy.stored.authority xs = none) ∧
    ∀ xs ys, x.copy.stored.authority (xs ++ [.backing] ++ ys) =
      x.stored.authority (xs ++ [.backing] ++ ys) := by
  refine ⟨?_,rfl,fun _ _ => Iff.rfl,fun _ plain => Authority.inline _ plain,?_⟩
  · simp only [Element.copy,Authority.repeated]
  · exact Authority.shared _

-- The operation on one accepted visit is independent of the depth of
-- the enclosing call tree and of the representation of component types.
inductive Columns where
  | single (element : Layout)
  | pair (key value : Layout)

def Row : Columns → Type
  | .single e => Element e
  | .pair key value => Element key × Element value

def copied : (c : Columns) → Row c → Row c
  | .single _,x => x.copy
  | .pair ..,(key,value) => (key.copy,value.copy)

theorem copiedTwice (c : Columns) (r : Row c) :
    copied c (copied c r) = copied c r := by
  cases c with
  | single _ => exact (copyLaw _).1
  | pair _ _ => exact Prod.ext (copyLaw r.1).1 (copyLaw r.2).1

-- Input and output kinds differ. A string can be an element, but is
-- never itself an unpackable source. A map contributes indivisible
-- pairs. Matching columns require the same resolved types and layouts.
inductive Origin : Columns → Type where
  | array {t : Layout} (extent : Nat) : Origin (.single t)
  | slice {t : Layout} : Origin (.single t)
  | dynamic {t : Layout} : Origin (.single t)
  | inlineDynamic {t : Layout} (capacity : Nat) : Origin (.single t)
  | set {t : Layout} : Origin (.single t)
  | map {k v : Layout} : Origin (.pair k v)

inductive Target : Columns → Type where
  | constant {t : Layout} : Target (.single t)
  | slice {t : Layout} : Target (.single t)
  | dynamic {t : Layout} : Target (.single t)
  | set {t : Layout} : Target (.single t)
  | map {k v : Layout} : Target (.pair k v)

variable {c : Columns}

def output (n : Nat) : {cols : Columns} → Target cols → Ground
  | .single e,.constant => .fixed n e.source
  | .single e,.slice => .slice e.source
  | .single e,.dynamic => .dynamic e.source
  | .single e,.set => .set e.source
  | .pair a b,.map => .map a.source b.source

def inputShape : Origin c → Calls.Gather.Shape
  | .array _ | .slice => none
  | .dynamic | .inlineDynamic _ => some .growing
  | .set => some .keys
  | .map => some .pairs

def outputShape : Target c → Calls.Gather.Shape
  | .constant | .slice => none
  | .dynamic => some .growing
  | .set => some .keys
  | .map => some .pairs

def accepts (dst : Target c) (src : Origin c) :=
  Calls.Gather.spreadable (outputShape dst) (inputShape src)

def extent (n : Nat) : Origin c → Prop
  | .array len => n = len
  | .inlineDynamic cap => n ≤ cap
  | _ => True

-- The native iterator supplies occurrences. A sequence has one order.
-- Tables may enumerate in any permutation, including every distinct
-- occurrence of keys whose native comparison is non-reflexive.
def order (src : Origin c) (contents visits : List (Row c)) : Prop :=
  if Calls.Gather.keyed (inputShape src) then visits.Perm contents else visits = contents

def Spreads (dst : Target c) (src : Origin c) (contents batch : List (Row c)) : Prop :=
  accepts dst src ∧ extent contents.length src ∧
  ∃ visits, order src contents visits ∧ batch = visits.map (copied c)

theorem extentPreserved {dst : Target c} {src contents batch}
    (ok : Spreads dst src contents batch) : batch.length = contents.length := by
  obtain ⟨_,_,visits,h,rfl⟩ := ok
  rw [List.length_map]
  unfold order at h
  split at h
  · exact h.length_eq
  · rw [h]

theorem sequenceOrder {dst : Target c} {src contents batch}
    (ok : Spreads dst src contents batch)
    (ordered : Calls.Gather.keyed (inputShape src) = false) :
    batch = contents.map (copied c) := by
  obtain ⟨_,_,visits,h,rfl⟩ := ok
  simp [order,ordered] at h
  rw [h]

theorem mapOrder (xs ys : List (Element k × Element v)) :
    Spreads (.map : Target (.pair k v)) .map xs ys ↔
    ∃ entries : List (Element k × Element v), entries.Perm xs ∧ ys = entries.map fun x => (x.1.copy,x.2.copy) := by
  simp [Spreads,accepts,extent,order,outputShape,inputShape,Calls.Gather.keyed,
    Calls.Gather.spreadable]
  rfl

end Production.Standard.General.Gather

import P3GeneralPure
import P3GeneralDigits

namespace Production.Standard.General.Exact
open PartC Control Numbers
set_option autoImplicit false

-- A directly copied numeric value retains no mutable backing from
-- the other named owner. A fresh result may move. Aggregate assignment
-- copies the reference fields instead.
structure StoredNumber where
  value : Numbers.Number
  storage : List Window

inductive Policy where
  | shallow
  | move
  | clone

def copy (mode : Policy) (fromValue target : StoredNumber) :=
  target.value = fromValue.value ∧
    match mode with
    | .shallow | .move => target.storage = fromValue.storage
    | .clone => ∀ x ∈ fromValue.storage, ∀ y ∈ target.storage, ¬sameAllocation x.base y.base

theorem noNamedAlias {x y} (deep : copy .clone x y) {v}
    (has : v ∈ x.storage) : v ∉ y.storage :=
  fun also => deep.2 v has v also ⟨rfl,rfl⟩

-- Prepare the complete right hand side before destroying any target.
-- Destination evaluation and any read needed for a compound assignment
-- occur outside this continuation, under the ordinary place rules.
variable {α : Type} {p : Project α}
def replaceAll (prepare retireOld : Term α) (install retain : List α → Term α) : Term α :=
  .bind prepare fun xs => .bind (retain xs) fun kept => sequence retireOld (install kept)

theorem beforeDrop {install : List α → Term α} {prepare retireOld h n xs ys k j vals kept u i zs r t l}
    {retain : List α → Term α}
    (read : Runs p prepare h n xs (.normal vals) k j)
    (hold : Runs p (retain vals) k j ys (.normal kept) u i)
    (write : Runs p (sequence retireOld (install kept)) u i zs r t l) :
    Runs p (replaceAll prepare retireOld install retain) h n (xs ++ (ys ++ zs)) r t l :=
  bind read (bind hold write)

end Production.Standard.General.Exact


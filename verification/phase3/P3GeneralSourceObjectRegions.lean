import P3GeneralSourceObjectScan

namespace Production.Standard.General.Source.Raw.Objects
open PartC (Ref Value)
set_option autoImplicit false

-- Offsets are relative to a naturally aligned allocation. Unrelated
-- object generations never overlap. No order on their native addresses
-- is needed for the default allocator.
structure Group where
  base : Ref
  stop : Nat
  align : Nat
  deriving DecidableEq

def Group.width (g : Group) := g.stop - g.base.offset

def Group.holds (g : Group) (p : Ref) (n : Nat) : Bool :=
  Production.origin g.base == Production.origin p && g.base.offset ≤ p.offset && p.offset+n ≤ g.stop

def before (x y : Region) : Bool :=
  if x.base.object != y.base.object then x.base.object < y.base.object
  else if x.base.generation != y.base.generation then x.base.generation < y.base.generation
  else if x.base.offset != y.base.offset then x.base.offset < y.base.offset
  else x.size ≥ y.size

def insert (gs : List Group) (r : Region) : List Group := Id.run do
  let last := r.base.offset+r.size
  if let g::tail := gs then
    if Production.origin g.base == Production.origin r.base && (r.base.offset < g.stop ||
        r.base == g.base || (r.size == 0 && r.base.offset == g.stop)) then
      return {g with stop := max g.stop last, align := max g.align r.align}::tail
  return ⟨r.base,last,r.align⟩::gs

def organize (rs : List Region) : Except Fault (List Group) := do
  let groups := ((rs.mergeSort before).foldl insert []).reverse
  for g in groups do
    if g.align == 0 || g.base.offset % g.align != 0 then throw .unsupportedReference
  -- An empty view on the boundary between two disjoint buffers
  -- has two possible owners. Selecting either one would be arbitrary.
  for r in rs do
    if (groups.filter (·.holds r.base r.size)).length != 1 then throw .unsupportedReference
  return groups

abbrev Moves := List (Group × Ref)

def shift (g : Group) (dest p : Ref) : Ref :=
  plus dest (p.offset-g.base.offset)

def translate (moves : Moves) (p : Ref) (size : Nat) : Option Ref := do
  let [(g,d)] := moves.filter (fun x => x.1.holds p size) | none
  return shift g d p

theorem within {g : Group} {p : Ref} {size : Nat} (h : g.holds p size) (d : Ref) :
    Production.origin (shift g d p) = Production.origin d ∧
    (shift g d p).offset + size ≤ d.offset + g.width := by
  simp [Group.holds] at h
  exact ⟨rfl,by simp only [shift,plus,Group.width]; omega⟩

theorem displacement {g : Group} {p q : Ref} {n m : Nat} (hp : g.holds p n)
    (hq : g.holds q m) (d : Ref) :
    (shift g d p).offset + q.offset = (shift g d q).offset + p.offset := by
  simp [Group.holds] at hp hq
  simp only [shift,plus]
  omega

theorem preservesIdentity {g : Group} {p q : Ref} {n m : Nat} (hp : g.holds p n)
    (hq : g.holds q m) (d : Ref) :
    shift g d p = shift g d q ↔ p = q := by
  have e := displacement hp hq d
  constructor
  · intro eq
    rw [eq] at e
    have offsets := (Nat.add_left_cancel e).symm
    have roots : Production.origin p = Production.origin q := by
      simp [Group.holds] at hp hq
      exact hp.1.1.symm.trans hq.1.1
    cases p
    cases q
    simp [Production.origin] at roots
    simpa [roots] using offsets
  · exact congrArg _

theorem distinctGroups (a b : Group) (p q d f : Ref) (h : Production.origin d ≠ Production.origin f) :
    shift a d p ≠ shift b f q :=
  fun eq => by
    have same := congrArg Production.origin eq
    exact h same

end Production.Standard.General.Source.Raw.Objects

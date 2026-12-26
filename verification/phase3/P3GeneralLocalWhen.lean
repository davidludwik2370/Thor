import P3GeneralAgenda

namespace Production.Standard.General.Source.Sequence.Fold.LocalWhen
open PartC
set_option autoImplicit false

-- In one local declaration scope, list the native when guards in
-- collection order (include nested arms before the next sibling).
-- Each constant carries the path to its containing statement list.
-- Unconditional declarations enter on reaching that list, even those
-- written after the next guard. Only selected branches contribute names.
structure Layout where
  initial : List Names.Entry
  guards : List Callee
  constants : List (Catalog.Guarded Names.Entry)

-- Entries from this guard or later ones cannot participate in deciding
-- it, even when the final answers are already known. A pending path
-- contributes no names yet. Global lookup continues to use the project's
-- ordinary prerequisite check with this same lexical cursor.
def collecting (l : Layout) (a : Catalog.Answers) (key : Callee) : Option Catalog.Block := do
  guard (l.guards.Nodup ∧ key ∈ l.guards)
  let seen := fun k => if l.guards.idxOf k < l.guards.idxOf key then a k else none
  return ⟨l.initial,[],Catalog.present seen l.constants⟩

-- Native statement checking uses the complete constant frame AND the
-- ordinary variable cursor. The original condition is checked in this
-- scope. The resulting statement branch need not be the collecting arm.
def statements (l : Layout) (a : Catalog.Answers)
    (earlier later : List Names.Entry) : Option Catalog.Block := do
  guard (l.guards.Nodup)
  guard (l.constants.all fun d => (Catalog.active a d.path).isSome)
  return ⟨l.initial ++ earlier,later,Catalog.present a l.constants⟩

def inside (u : Catalog.UseSite) (block : Catalog.Block) :=
  {u with blocks := block :: u.blocks}

theorem prefixOnly {l : Layout} {a b : Catalog.Answers} {key : Callee}
    (same : ∀ k, l.guards.idxOf k < l.guards.idxOf key → a k = b k) :
    collecting l a key = collecting l b key := by
  have eq : (fun k => if l.guards.idxOf k < l.guards.idxOf key then a k else none) =
      (fun k => if l.guards.idxOf k < l.guards.idxOf key then b k else none) := by
    funext k
    split
    · apply same; assumption
    · rfl
  unfold collecting
  rw [eq]

theorem selected {l : Layout} {a earlier later block d}
    (done : statements l a earlier later = some block) (seen : d ∈ block.constants) :
    ∃ path, Catalog.Guarded.mk path d ∈ l.constants ∧ Catalog.active a path = some true := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨_,_,yes⟩ := Option.bind_eq_some_iff.mp rest
  cases yes
  exact Catalog.available (xs := l.constants) (answers := a) seen

end Production.Standard.General.Source.Sequence.Fold.LocalWhen

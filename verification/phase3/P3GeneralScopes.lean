import P3GeneralCells
import P3CallProofs

/- Lexical slots, physical instances and paths to their storage. An
   occurrence does not introduce a new identity by changing its spelling,
   file of use, import alias, or chosen presentation. -/
namespace Production.Standard.General
open PartC
set_option autoImplicit false

-- A specialization includes compile-time values as well as types.
-- Each declared name has its own site, including in a result list.
def identity (binding : PartC.Binding) : Callee :=
  (binding.declaration,binding.specialization)

theorem identityExact (x y : PartC.Binding) :
    identity x = identity y ↔
    x.declaration = y.declaration ∧ x.specialization = y.specialization := by
  simp [identity]

inductive Lifetime where
  | persistent
  | local (activation : Nat)
  deriving DecidableEq

-- A fresh activation identifies *each entry* to the scope, including
-- a new loop iteration, not just each invocation of its procedure.
structure Slot where
  declared : Callee
  life : Lifetime
  deriving DecidableEq

def slot (key : Callee) (persistent : Bool) (entry : Nat) : Slot :=
  ⟨key,if persistent then .persistent else .local entry⟩

theorem slotExact (a b : Callee) (p q : Bool) (i j : Nat) :
    slot a p i = slot b q j ↔ a = b ∧ p = q ∧ (p = true ∨ i = j) := by
  cases p <;> cases q <;> simp [slot]

-- Frames are ordered from innermost to outermost. The payload can be
-- a single declaration or an overload set. Construction and duplicate
-- checks are separate from resolving the nearest visible group.
abbrev Lexical (α : Type) := List (List (String × α))
def nearest {α : Type} (env : Lexical α) (name : String) := env.flatten.lookup name

theorem shadows {α : Type} (inner : List (String × α)) (outer : Lexical α)
    (key : String) (v : α) (found : inner.lookup key = some v) :
    nearest (inner::outer) key = some v := by
  simp [nearest,List.lookup_append,found]

theorem inherits {α : Type} (inner : List (String × α)) (outer : Lexical α)
    (key : String) (absent : inner.lookup key = none) :
    nearest (inner::outer) key = nearest outer key := by
  simp [nearest,List.lookup_append,absent]

theorem origin {α : Type} (env : Lexical α) (key : String) (v : α) :
    nearest env key = some v ↔
      ∃ prior rest, env.flatten = prior ++ (key,v)::rest ∧
        ∀ p ∈ prior, (key != p.1) = true := List.lookup_eq_some_iff

namespace Locals
open Calls

-- A successful binding extends only this scope. The old entry still
-- exists for uses already bound to it and for the enclosing block.
theorem extended {s next : Block} {x : Node} {t : Ty} {fixed code}
    (bound : s.bind x t fixed code = some next) :
    next.check.locals =
      (x.text,⟨t,x.site,fixed,.inferred,none,false⟩)::s.check.locals ∧
    next.code = s.code ++ code := by
  simp [Block.bind,guard,Option.bind_eq_some_iff] at bound
  obtain ⟨_,_,rfl⟩ := bound
  exact ⟨rfl,rfl⟩

theorem visible {s next : Block} {x : Node} {t : Ty} {fixed code}
    (bound : s.bind x t fixed code = some next) :
    next.check.locals.lookup x.text = some ⟨t,x.site,fixed,.inferred,none,false⟩ ∧
    ∀ name, name ≠ x.text → next.check.locals.lookup name = s.check.locals.lookup name := by
  rw [(extended bound).1]
  constructor
  · simp
  · intro name different
    simp [List.lookup_cons,show (name == x.text) = false by simpa using different]

theorem receiver (v : Calls.Binding) (field : Field) :
    (Promotion.member v field).atName = v.atName ∧
    (Promotion.member v field).fixed = v.fixed ∧
    (Promotion.member v field).read v.atName =
      [.read v.atName v.atName,.project (Promotion.within v field)] := ⟨rfl,rfl,rfl⟩

theorem frameUpdate (f : Frame) (p : Site) (v : Datum) :
    (f.write p v).cells.lookup p = some v ∧
    (f.write p v).scopes = f.scopes ∧ (f.write p v).stack = f.stack ∧
    ∀ q, q ≠ p → (f.write p v).cells.lookup q = f.cells.lookup q := by
  refine ⟨by simp [Frame.write],rfl,rfl,?_⟩
  intro q ne
  have diff : (q == p) = false := by simpa using ne
  simp [Frame.write,List.lookup_cons,diff]
  generalize f.cells = cells
  induction cells with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k,u⟩
    by_cases same : k = p
    · subst k
      simp [List.lookup_cons,diff,ih]
    · have other : (k != p) = true := by simpa using same
      simp [List.lookup_cons,other,ih]

-- A nested call may have the very same declaration sites. Updating
-- the nested activation does not overwrite a suspended caller's slots.
theorem nested (s : State) (fs : Package) (p atName : Site) (stored : Datum)
    (vs todo pending outer) (ready : s.frame.stack = stored::vs) :
    let f : Frame := {s.frame with scopes := ⟨todo,pending⟩::outer, stack := vs}
    advance s (.bind p atName) todo pending outer fs =
      some (.advance p none ⟨f.write atName stored,s.saved⟩) := by
  simp [advance,ready,Frame.write]

end Locals
end Production.Standard.General

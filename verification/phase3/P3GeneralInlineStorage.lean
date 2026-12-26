import P3GeneralOriginActions
import P3GeneralHeaders

namespace Production.Standard.General.History.SourcePlace.Inline
open PartC Lifetime Control
set_option autoImplicit false

-- Native leaf representations come from the selected target. Pointer
-- and slice headers are leaves. Reaching their backing is a separate
-- operation. No child constructor accepts a byte offset from the caller.
inductive Form where
  | leaf (repr : Representation Ground) (alignment : Nat)
  | fixed (count : Nat) (element : Form)
  | record (key : Callee) (tag : String) (fields : List (String × Site × Form))

structure Format where
  repr : Representation Ground
  alignment : Nat

-- Ordinary struct layout, including padding before each field and
-- tail padding used as the stride of an array of records.
def advance (past : Nat × Nat) (f : Format) : Nat × Nat :=
  (Standard.Calls.align past.1 f.alignment + f.repr.width, max past.2 f.alignment)

mutual
def Form.format : Form → Format
  | .leaf t a => ⟨t,a⟩
  | .fixed n elem =>
    let el := elem.format
    ⟨Calls.extent el.repr n,el.alignment⟩
  | .record k tag fields =>
    let (offset,a) := (formats fields).foldl advance (0,1)
    ⟨⟨.declared k,tag,Standard.Calls.align offset a⟩,a⟩

def formats : List (String × Site × Form) → List Format
  | [] => []
  | (_,_,t)::more => t.format :: formats more
end

theorem layoutOf (k tag fields) :
    (Form.record k tag fields).format.repr.width =
      let (offset,a) := (formats fields).foldl advance (0,1)
      Standard.Calls.align offset a := by
  rw [Form.format]

-- A resolved type expression is shared by every name in a group.
-- Retain the declaration token for the path, including through aliases.
abbrev Nodes := List Standard.Calls.Node
def members (resolve : Nodes → Option Form) (groups : List Standard.Calls.Group) :
    Option (List (String × Site × Form)) := do
  let fs ← groups.mapM fun (names,ty) => do
    guard (!names.isEmpty)
    let child ← resolve ty
    return names.map fun n => (n.text,n.site,child)
  let rows := fs.flatten
  guard ((rows.map Prod.fst).filter (· != "_")).Nodup
  return rows

-- An item already has its evaluated integral index. Negative indices
-- apply only to the Thor sequence policy at this source occurrence.
inductive Selector where
  | field (name : String)
  | item (native : Bool) (index : Int)

structure Part where
  path : Projection
  offset : Nat
  child : Form

def member (name : String) (past : Nat) : List (String × Site × Form) → Option Part
  | [] => none
  | (label,k,s)::fs =>
    let start := Standard.Calls.align past s.format.alignment
    if label == name then some ⟨.field k,start,s⟩
    else member name (start + s.format.repr.width) fs

def select : Form → Selector → Option Part
  | .record _ _ fs,.field name => do
    guard (name != "_" && (fs.filter fun x => x.1 == name).length == 1)
    member name 0 fs
  | .fixed n child,.item native i => do
    let j := if native then i else Standard.Calls.position n i
    guard (0 ≤ j ∧ j < (n : Int))
    return ⟨.item j.toNat,j.toNat * child.format.repr.width,child⟩
  | _,_ => none

-- The selector can never pick an unrelated sibling just because its
-- representation has the same width.
theorem fromMember {name past fs part} (hit : member name past fs = some part) :
    ∃ k, (name,k,part.child) ∈ fs ∧ part.path = .field k := by
  induction fs generalizing past with
  | nil => contradiction
  | cons row more ih =>
    rcases row with ⟨label,k,s⟩
    simp only [member] at hit
    split at hit
    · rename_i same
      cases hit
      have eq := eq_of_beq same
      subst label
      exact ⟨k,List.mem_cons_self,rfl⟩
    · obtain ⟨key,inside,path⟩ := ih hit
      exact ⟨key,List.mem_cons_of_mem _ inside,path⟩

theorem atIndex {n t native i part} (hit : select (.fixed n t) (.item native i) = some part) :
    ∃ j : Nat, j < n ∧ part.path = .item j ∧ part.child = t ∧
      part.offset = j * t.format.repr.width ∧ (j : Int) = (if native then i else Standard.Calls.position n i) := by
  unfold select at hit
  obtain ⟨_,bounds,e⟩ := Option.bind_eq_some_iff.mp hit
  simp [guard,failure] at bounds
  cases e
  refine ⟨_,?_,rfl,rfl,rfl,?_⟩ <;> omega

end Production.Standard.General.History.SourcePlace.Inline

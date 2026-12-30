import StorageViews

namespace Practical.Storage.Typed
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Objects
open History.SourcePlace.Calls.Replay.Loans
set_option autoImplicit false

def ready (h : Heap) (x : RegionView) :=
  decide (x.used ≤ x.path.allocation.size ∧
    x.path.allocation.base.offset + x.path.allocation.size ≤ x.limit ∧
    0 < x.baseAlignment) && available h x.path

theorem ready_iff {h x} : ready h x ↔ Safe h x := by
  rw [ready,Bool.and_eq_true,decide_eq_true_eq,History.SourcePlace.Calls.Replay.Loans.live]
  rfl

-- Each selected field comes from the parent type and declaration at
-- that index. Recompute the record layout before trusting its offsets.
abbrev Labels := Ground → List Site

def fieldsOf : Form → Option (List Ground)
  | .record fields => some fields
  | _ => none

def fieldAt (t : Table) (names : Labels) (ty : Ground) (x : RegionView)
    (index : Nat) (name : Site) (cell : Ground) (s : Slot) (wr : Bool) : Option RegionView := do
  let entry ← t.lookup ty
  let fields ← fieldsOf entry.form
  let canonical ← Production.Standard.General.Source.Raw.Objects.layout t (.record fields)
  guard (entry.size = canonical.size ∧ entry.offsets = canonical.offsets ∧
    (names ty)[index]? = some name ∧ (names ty).length = fields.length)
  member t fields index cell x s name wr

theorem field_exact {t names ty x i name cell s wr y}
    (made : fieldAt t names ty x i name cell s wr = some y) :
    ∃ parent fields offset,
      t.lookup ty = some parent ∧ parent.form = .record fields ∧
      (names ty)[i]? = some name ∧ fields[i]? = some cell ∧
      parent.offsets[i]? = some offset ∧
      y.path.allocation.base = plus x.path.allocation.base offset ∧
      member t fields i cell x s name wr = some y := by
  unfold fieldAt at made
  obtain ⟨p,look,tail⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨fields,form,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨canonical,checked,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,agree,mem⟩ := Option.bind_eq_some_iff.mp tail
  simp [guard] at agree
  obtain ⟨raw,off,_,build,slot,matchTy,_,_,proj⟩ := member_exact mem
  cases checked.symm.trans build
  have parent : p.form = .record fields := by
    cases eq : p.form <;> simp [eq,fieldsOf] at form
    exact congrArg Form.record form
  exact ⟨p,fields,off,look,parent,agree.2.2.1,matchTy,by rw [agree.2.1];exact slot,
    (project_ok proj).base,mem⟩

-- The result type of one selection becomes the input type of the next.
inductive Chain (t : Table) (names : Labels) (root : Ground) (x : RegionView) :
    Ground → RegionView → Prop
  | first {i n a s wr y} :
    fieldAt t names root x i n a s wr = some y → Chain t names root x a y
  | more {a y i n b s wr z} : Chain t names root x a y →
    fieldAt t names a y i n b s wr = some z → Chain t names root x b z

theorem embedding {t names h root x result y} (ok : ready h x)
    (steps : Chain t names root x result y) :
    Safe h y ∧ Own.Source.Forward x.path y.path ∧
    (y.path.allocation.mutable → x.path.allocation.mutable) := by
  apply promoted (ready_iff.mp ok) (t := t)
  induction steps with
  | first eq =>
    obtain ⟨_,_,_,_,_,_,_,_,_,made⟩ := field_exact eq
    exact .first made
  | more _ eq ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,made⟩ := field_exact eq
    exact .next ih made

-- A resolved representation supplies both the nominal type and the
-- byte requirement. Equal widths do not authorize a conversion.
def typedAt (t : Table) (ty : Ground) (repr : Representation Ground)
    (x : RegionView) (s : Slot) (i : Nat) (wr : Bool) : Option RegionView := do
  let info ← t.lookup ty
  guard (repr.source = ty ∧ repr.width = info.size.bytes)
  projectAt x s [] i info.size wr

theorem typed_access {t ty repr h x s i wr y} (entry : ready h x)
    (made : typedAt t ty repr x s i wr = some y) :
    repr.source = ty ∧ repr.width = y.used ∧ Safe h y ∧
    y.path.read h 0 repr.width ∧ ¬y.path.release h := by
  unfold typedAt at made
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨_,matchTy,proj⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard] at matchTy
  have q := project_ok proj
  obtain ⟨safe,_,_,no,_⟩ := project_safe (ready_iff.mp entry) proj
  refine ⟨matchTy.1,matchTy.2.trans q.prefixSize.symm,safe,?_,no⟩
  exact (active_read safe.2 (fun _ _ _ => false)).2 _ _ (by simp [matchTy.2,q.extent])

structure Column where
  view : RegionView
  element : Size
  len : Nat
  wr : Bool
  home : Slot

def fetch (c : Column) (i : Nat) :=
  portion c.view c.home c.element c.len i 1 c.wr

inductive Matched (relation : Column → RegionView → Prop) : List Column → List RegionView → Prop
  | nil : Matched relation [] []
  | cons {c cs r rs} : relation c r → Matched relation cs rs → Matched relation (c::cs) (r::rs)

theorem zip {h : Heap} {cols : List Column} {i : Nat} {items}
    (inputs : ∀ c ∈ cols, ready h c.view)
    (read : cols.mapM (fun c => fetch c i) = some items) :
    Matched (fun c y => i < c.len ∧ Safe h y ∧
      y.path.allocation.base.offset = c.view.path.allocation.base.offset + i*c.element.bytes ∧
      idOf y.path = idOf c.view.path ∧ y.path.allocation.owner = none ∧
      (c.wr → c.view.path.allocation.mutable)) cols items := by
  induction cols generalizing items with
  | nil => cases read;exact .nil
  | cons c cs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨item,ok,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨ys,more,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨bound,safe,_,facts⟩ := portion_ok (ready_iff.mp (inputs c (List.mem_cons_self ..))) ok
    exact .cons ⟨bound,safe,facts⟩ (ih (fun d mem => inputs d (List.mem_cons_of_mem _ mem)) more)

end Practical.Storage.Typed

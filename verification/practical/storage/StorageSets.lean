import StorageSequence
import P3GeneralSourceSets

namespace Practical.Storage.Keys
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.General.Source.Raw.Sets
set_option autoImplicit false

variable {e : Gather.Layout}

-- The native test can be nonreflexive. Never replace a matched key by
-- an equal value backed by a different allocation.
theorem hit {α : Type} (same : α → α → Bool) (x : α) (xs : List α)
    (yes : Table.Native.found ⟨same,false⟩ x xs) :
    Table.Native.insert ⟨same,false⟩ x xs = xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases eq : same x y
    · have rest : Table.Native.found ⟨same,false⟩ x ys := by
        simpa [Table.Native.found,eq] using yes
      simp [Table.Native.insert,eq,ih rest]
    · simp [Table.Native.insert,eq]

theorem first_removed {α : Type} (same : α → α → Bool) (x : α) (xs : List α) :
    Table.Native.remove ⟨same,false⟩ x xs = xs ∨
    ∃ pre y post, xs = pre ++ y::post ∧ (∀ z ∈ pre, same x z = false) ∧
      same x y ∧ Table.Native.remove ⟨same,false⟩ x xs = pre ++ post := by
  induction xs with
  | nil => exact .inl rfl
  | cons y ys ih =>
    cases eq : same x y with
    | true => exact .inr ⟨[],y,ys,rfl,by simp,eq,by simp [Table.Native.remove,eq]⟩
    | false =>
      rcases ih with keep|⟨pre,z,post,rfl,skip,yes,rest⟩
      · exact .inl (by simp [Table.Native.remove,eq,keep])
      exact .inr ⟨y::pre,z,post,rfl,by simp [eq];exact skip,yes,by simp [Table.Native.remove,eq,rest]⟩

theorem insert_exact (same : Compare e) (xs : List (Key e)) (key : Key e) :
    change same false xs key =
      if Table.Native.found ⟨same,false⟩ key.copy xs then xs else xs ++ [key.copy] := by
  split
  · exact hit _ _ _ (by assumption)
  · exact (Table.Native.noMatch _ _ _ (Bool.eq_false_iff.mpr (by assumption))).1

def backed (h : Heap) (key : Key e) :=
  ∀ i r, (i,r) ∈ key.stored.contents.raw.references →
    live h.shared r ∧ h.shared.owners.lookup (origin r) = key.epoch i

theorem borrow_exact {h : Heap} {x : Key e} :
    backed h x.copy ↔ backed h x := Iff.rfl

theorem changed {r : Reading e} {h drop p v addr ys}
    (update : result r h (.change drop) [p,v] (.write addr ys)) :
    addr = p ∧ ∃ xs key, r.atPlace h p = some xs ∧ r.repr.element e v = some key ∧
      (∀ y ∈ ys, y ∈ xs ∨ drop = false ∧ y = key.copy) ∧
      (∀ k, (∀ y ∈ xs, backed k y) → backed k key → ∀ y ∈ ys, backed k y) := by
  change addr = p ∧ ∃ xs key, _ ∧ _ ∧ ys.Perm (change (r.compare h) drop xs key) at update
  obtain ⟨addrEq,xs,key,atP,read,order⟩ := update
  have all : ∀ y ∈ ys, y ∈ xs ∨ drop = false ∧ y = key.copy := by
    intro y mem
    have inOut := order.mem_iff.mp mem
    cases drop
    · rw [insert_exact] at inOut
      split at inOut
      · exact Or.inl inOut
      · simpa using inOut
    · left
      change y ∈ Table.Native.remove ⟨r.compare h,false⟩ key xs at inOut
      rcases first_removed (r.compare h) key xs with miss|⟨a,b,c,eq,_,_,keep⟩
      · exact miss ▸ inOut
      rw [keep] at inOut
      rw [eq]
      simp only [List.mem_append,List.mem_cons] at inOut ⊢
      exact inOut.imp_right Or.inr
  refine ⟨addrEq,xs,key,atP,read,all,?_⟩
  intro k prev next y mem
  rcases all y mem with earlier|⟨_,rfl⟩
  · exact prev _ earlier
  · exact borrow_exact.mpr next

-- A key copy still points into the original storage. Retiring that
-- generation or transferring the title makes the copy stale as well.
theorem borrowed_key {h : Heap} {x : Key e} {i r}
    (mem : (i,r) ∈ x.stored.contents.raw.references) (ok : backed h x) :
    x.copy.current h i ∧ ¬backed (retire h r) x.copy ∧
    ∀ t, x.epoch i = some t → ¬backed (Standard.Flow.reissue h (origin r) t) x.copy := by
  obtain ⟨alive,issued⟩ := ok i r mem
  refine ⟨⟨r,mem,alive,issued⟩,?_,?_⟩
  · intro post
    exact ((releasedViews h.shared r r).mp (post i r mem).1).2 ⟨rfl,rfl⟩
  intro t eq post
  have now := (post i r mem).2
  change (Standard.Flow.reissue h (origin r) t).shared.owners.lookup (origin r) = x.epoch i at now
  simp [Standard.Flow.reissue,eq] at now

-- Shallow headers share a table only while both still name its current
-- generation. Checking the table alone cannot grant access to a key.
def inspect (h : Heap) (db : Ref → List (Key e)) (a : AccessPath) (x : Key e) :=
  active h a ∧ x ∈ db a.allocation.base ∧ backed h x

theorem shallow {h} {a b : AccessPath} (db : Ref → List (Key e)) (ys : List (Key e))
    (same : a.allocation.base = b.allocation.base) (x) :
    inspect h (fun r => if r = a.allocation.base then ys else db r) b x ↔
      active h b ∧ x ∈ ys ∧ backed h x := by
  simp [inspect,same]

-- Distinct table locations may reside in a single allocation. Their
-- contents are independent even when their lifetimes end together.
theorem separate {h} {a b : AccessPath} (db : Ref → List (Key e)) (ys : List (Key e))
    (different : b.allocation.base ≠ a.allocation.base) (x) :
    inspect h (fun r => if r = a.allocation.base then ys else db r) b x ↔ inspect h db b x := by
  simp [inspect,different]

theorem fold_keeps {α : Type} {f : List α → α → List α} (p : α → Prop)
    (step : ∀ xs x, (∀ a ∈ xs, p a) → p x → ∀ b ∈ f xs x, p b)
    {xs ys} (initial : ∀ a ∈ xs, p a) (items : ∀ x ∈ ys, p x) :
    ∀ b ∈ List.foldl f xs ys, p b := by
  induction ys generalizing xs with
  | nil => exact initial
  | cons x rest ih =>
    exact ih (step _ _ initial (items x (List.mem_cons_self ..)))
      (fun a mem => items a (List.mem_cons_of_mem _ mem))

theorem insert_keeps (same : Compare e) (h : Heap) (xs : List (Key e)) (x)
    (stock : ∀ a ∈ xs, backed h a) (incoming : backed h x) :
    ∀ b ∈ Table.Native.insert ⟨same,false⟩ x xs, backed h b := by
  cases found : Table.Native.found ⟨same,false⟩ x xs
  · rw [(Table.Native.noMatch _ _ _ found).1]
    intro value mem
    simp only [List.mem_append,List.mem_singleton] at mem
    rcases mem with keep|rfl
    · exact stock value keep
    · exact incoming
  · rw [hit _ _ _ found]
    exact stock

theorem erase_keeps (same : Compare e) (h : Heap) (xs : List (Key e)) (x)
    (stock : ∀ a ∈ xs, backed h a) :
    ∀ b ∈ Table.Native.remove ⟨same,false⟩ x xs, backed h b := by
  rcases first_removed same x xs with miss|⟨a,b,c,eq,_,_,keep⟩
  · exact miss.symm ▸ stock
  rw [keep]
  rw [eq] at stock
  intro x mem
  apply stock
  simp only [List.mem_append,List.mem_cons] at mem ⊢
  exact mem.imp_right Or.inr

theorem literal_keeps {h : Heap} (same : Compare e) {xs}
    (keys : ∀ x ∈ xs, backed h x) : ∀ y ∈ literal same xs, backed h y := by
  change ∀ y ∈ xs.foldl (fun ys x => Table.Native.insert ⟨same,false⟩ x.copy ys) [], backed h y
  refine fold_keeps (backed h) ?_ (by simp) keys
  intro ys x stock good
  exact insert_keeps same h ys x.copy stock (borrow_exact.mpr good)

theorem algebra_keeps {h : Heap} {same : Compare e} {op inPlace xs ys out}
    (left : ∀ x ∈ xs, backed h x) (right : ∀ y ∈ ys, backed h y)
    (result : combine same op inPlace xs ys out) : ∀ z ∈ out, backed h z := by
  obtain ⟨a,b,leftOrder,rightOrder,finalOrder⟩ := result
  have copies (values : List (Key e)) (ok : ∀ x ∈ values, backed h x) :
      ∀ x ∈ values.map Gather.Element.copy, backed h x := by
    intro x mem
    obtain ⟨y,found,rfl⟩ := List.mem_map.mp mem
    exact borrow_exact.mpr (ok y found)
  have first : ∀ x ∈ a, backed h x := by
    intro x mem
    have inList := leftOrder.mem_iff.mp mem
    split at inList
    · exact left _ inList
    · exact copies xs left _ inList
  have second : ∀ y ∈ b, backed h y := fun y mem => copies ys right _ (rightOrder.mem_iff.mp mem)
  have add (values : List (Key e)) (ok : ∀ x ∈ values, backed h x) :
      ∀ x ∈ Table.Native.addAll ⟨same,false⟩ values, backed h x :=
    fold_keeps (backed h) (insert_keeps same h) (by simp) ok
  have base : ∀ x ∈ (if inPlace then a else Table.Native.addAll ⟨same,false⟩ a), backed h x := by
    split
    · exact first
    · exact add _ first
  suffices all : ∀ x ∈ Table.Native.apply ⟨same,false⟩ a b inPlace op, backed h x from
    fun z mem => all z (finalOrder.mem_iff.mp mem)
  cases op <;> simp only [Table.Native.apply]
  case union => exact fold_keeps (backed h) (insert_keeps same h) base second
  case intersection =>
    split
    · refine fold_keeps (backed h) ?_ first first
      intro vs x prev _
      split
      · exact prev
      · exact erase_keeps same h _ _ prev
    · exact add _ (fun x mem => first x (List.mem_filter.mp mem).1)
  case difference =>
    split
    · exact fold_keeps (backed h) (fun vs x prev _ => erase_keeps same h vs x prev) first second
    · exact add _ (fun x mem => first x (List.mem_filter.mp mem).1)
  case symmetric =>
    refine fold_keeps (backed h) ?_ base second
    intro vs x prev good
    unfold Table.Native.toggle
    split
    · exact erase_keeps same h _ _ prev
    · exact insert_keeps same h _ _ prev good

end Practical.Storage.Keys

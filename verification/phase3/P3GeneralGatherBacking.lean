import P3GeneralGatherFailure

/- Project an ordered sequence spread from the existing memory model.
   The logical count is never inferred by dividing a byte count. Do not
   follow embedded pointers here. A spread copies those pointers and
   their original access facts, including on repeated visits. -/
namespace Production.Standard.General.Gather
open PartC
set_option autoImplicit false
variable {t : Layout}

-- Permissions and per-reference epochs belong to the stored value.
-- These projections use logical indices even at stride zero.
structure Backing (t : Layout) where
  elements : Elements t
  epoch : Option Nat
  rights : Nat → Authority
  stamps : Nat → Nat → Option Nat

def Backing.current (a : Backing t) (h : Heap) :=
  h.shared.owners.lookup (Production.origin a.elements.view.backing.base) = a.epoch

def Backing.atIndex (a : Backing t) (ptr : Nat) (h : Heap) (i : Nat) :
    Option (Element t) := do
  guard (h.shared.owners.lookup (Production.origin a.elements.view.backing.base) == a.epoch)
  let slot ← a.elements.atIndex true i
  let (storage,j) ← readable h slot.region 0 t.width
  let v := bytesAt ptr storage j t.width t.name
  if ok : v.bits.length = t.width then
    return ⟨⟨⟨v,rfl,ok⟩,a.rights i⟩,a.stamps i⟩
  else none

def snapshot (a : Backing t) (ptr : Nat) (h : Heap) :=
  (List.range a.elements.view.count).mapM (a.atIndex ptr h)

theorem seen {a : Backing t} {ptr h i x} (ok : a.atIndex ptr h i = some x) :
    a.current h ∧ ∃ cell block off, a.elements.atIndex true i = some cell ∧
      readable h cell.region 0 t.width = some (block,off) ∧
      x.stored.contents.raw = bytesAt ptr block off t.width t.name ∧
      x.stored.authority = a.rights i ∧ x.epoch = a.stamps i ∧
      Vetting.legal h (.read cell.region 0 t.width) := by
  unfold Backing.atIndex at ok
  obtain ⟨_,now,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨cell,slot,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨block,j⟩,mem,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure] at now
  dsimp only at ok
  split at ok
  · cases ok
    exact ⟨now,cell,block,j,slot,mem,rfl,rfl,rfl,_,mem⟩
  · contradiction

theorem indexed {a : Backing t} {ptr h xs} (ok : snapshot a ptr h = some xs) :
    xs.length = a.elements.view.count ∧
      ∀ i x, xs[i]? = some x → a.atIndex ptr h i = some x := by
  have all (is : List Nat) (ys : List (Element t))
      (read : is.mapM (a.atIndex ptr h) = some ys) :
      ys.length = is.length ∧
      ∀ (n : Nat) x, ys[n]? = some x → (is[n]?).bind (a.atIndex ptr h) = some x := by
    induction is generalizing ys with
    | nil =>
      simp at read
      subst ys
      simp
    | cons i is ih =>
      rw [List.mapM_cons] at read
      obtain ⟨x,atI,left⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rest,more,left⟩ := Option.bind_eq_some_iff.mp left
      cases left
      obtain ⟨len,idx⟩ := ih rest more
      refine ⟨by simp [len],?_⟩
      intro n y hAt
      cases n with
      | zero =>
        obtain rfl := Option.some.inj hAt
        exact atI
      | succ n => exact idx n y hAt
  obtain ⟨len,idx⟩ := all _ _ ok
  rw [List.length_range] at len
  refine ⟨len,?_⟩
  intro i x hit
  have bound := List.getElem?_eq_some_iff.mp hit
  have small : i < a.elements.view.count := by rw [← len]; exact bound.choose
  have pos : (List.range a.elements.view.count)[i]? = some i := by
    simp [small]
  have found := idx i x hit
  rw [pos] at found
  exact found

-- An array returned by value uses an already captured list. A live
-- sequence is observed in the heap of each accepted visit instead.
def observed (dst : Target (.single t)) (src : Origin (.single t))
    (a : Backing t) (ptr : Nat) (h : Heap) (batch : List (Element t)) :=
  Calls.Gather.keyed (inputShape src) = false ∧
  ∃ xs, snapshot a ptr h = some xs ∧ Spreads dst src xs batch

theorem snapshotEntries {dst src} {a : Backing t} {ptr h batch}
    (visit : observed dst src a ptr h batch) :
    batch.length = a.elements.view.count ∧
    ∀ i x, batch[i]? = some x → ∃ original,
      a.atIndex ptr h i = some original ∧ x = original.copy := by
  obtain ⟨ordered,xs,ok,spread⟩ := visit
  obtain ⟨len,idx⟩ := indexed ok
  have same : batch = xs.map Element.copy := sequenceOrder spread ordered
  rw [same]
  refine ⟨by simpa using len,?_⟩
  intro i x hit
  rw [List.getElem?_map] at hit
  obtain ⟨original,atI,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨original,idx i original atI,rfl⟩

theorem stale {a : Backing t} {ptr h i} (expired : ¬a.current h) :
    a.atIndex ptr h i = none := by
  cases found : a.atIndex ptr h i with
  | none => rfl
  | some x => exact (expired (seen found).1).elim

theorem empty {a : Backing t} (noneLeft : a.elements.view.count = 0) (ptr h) :
    snapshot a ptr h = some [] := by simp [snapshot,noneLeft]

-- Releasing the outer buffers cannot change the authority attached to
-- the copied header. Liveness of each pointee still needs its own proof.
theorem distinct {x : Element t} {h i} {ws : List Window} (ok : x.current h i)
    (apart : ∀ r, (i,r) ∈ x.stored.contents.raw.references →
      ∀ w ∈ ws, ¬sameAllocation w.base r) :
    ∃ r, (i,r) ∈ x.copy.stored.contents.raw.references ∧
      live (retireAll h ws).shared r ∧ x.copy.epoch i = x.epoch i := by
  obtain ⟨r,atI,mem,_⟩ := ok
  exact ⟨r,atI,(survivors h ws r).mpr ⟨mem,apart r atI⟩,rfl⟩

end Production.Standard.General.Gather

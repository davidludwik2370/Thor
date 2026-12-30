import StorageLayout

namespace Practical.Storage
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Practical.Own
set_option autoImplicit false

def updated (cells : List (Ref × Value)) (key : Ref) (value : Value) :=
  cells.map fun x => if x.1 == key then (key,value) else x

theorem update_lookup {xs : List (Ref × Value)} {target v} (hit : xs.lookup target = some v)
    (r : Ref) (rhs : Value) :
    (updated xs target rhs).lookup r = if r = target then some rhs else xs.lookup r := by
  by_cases same : r = target
  · subst r
    obtain ⟨prefix1,suffix1,eq,first⟩ := List.lookup_eq_some_iff.mp hit
    rw [eq]
    simp only [updated,List.map_append,List.map_cons,beq_self_eq_true,↓reduceIte]
    apply List.lookup_eq_some_iff.mpr
    refine ⟨_,_,rfl,?_⟩
    intro x inside
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp inside
    have neq := first y mem
    have different : y.1 ≠ target := by simp at neq; exact Ne.symm neq
    simp [different,Ne.symm different]
  · rw [ite_eq_right same]
    clear hit
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      simp only [updated,List.map_cons]
      by_cases hit : p.1 = target
      · simp only [hit,beq_self_eq_true,↓reduceIte,List.lookup,beq_eq_false_iff_ne.mpr same]
        exact ih
      · simp only [beq_eq_false_iff_ne.mpr hit,Bool.false_eq_true,↓reduceIte,List.lookup]
        cases r == p.1
        · exact ih
        · rfl

structure Stored (h k : Heap) (target : Ref) (i width : Nat) (rhs v : Value) : Prop where
  found : h.shared.objects.lookup target = some v
  fits : i + rhs.bits.length ≤ v.bits.length
  lookup : ∀ r, k.shared.objects.lookup r =
    if r = target then some (overwrite width v i rhs) else h.shared.objects.lookup r
  owners : k.shared.owners = h.shared.owners
  watermark : k.next = h.next
  loans : k.shared.loans = h.shared.loans
  pins : k.shared.pins = h.shared.pins

theorem write_exact {h k width w i rhs} (put : writeWindow width h w i rhs = some k) :
    w.mutable ∧ ∃ v, Stored h k (origin w.base) (w.base.offset+i) width rhs v := by
  unfold writeWindow at put
  obtain ⟨_,allowed,rest⟩ := Option.bind_eq_some_iff.mp put
  obtain ⟨⟨v,j⟩,read,done⟩ := Option.bind_eq_some_iff.mp rest
  have range := readFits read
  obtain ⟨before,hit,after⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp after
  cases same
  cases done
  exact ⟨by simpa [guard] using allowed,
    v,hit,range.2.2,fun r => update_lookup hit r _,rfl,rfl,rfl,rfl⟩

theorem store_checked {h : Heap} {x : RegionView} (valid : Safe h x) {perm}
    (access : perm x.path.path = none) (writable : x.path.allocation.mutable)
    {rhs : Value} {i} (fits : i + rhs.bits.length ≤ x.used) (width : Nat) :
    x.path.write perm h i rhs.bits.length ∧
    ∃ k v, writeWindow width h x.path.allocation i rhs = some k ∧
      Stored h k (origin x.path.allocation.base) (x.path.allocation.base.offset+i) width rhs v := by
  have legal := Own.Source.physical_read (a := x.path) valid.2.2 (Nat.le_trans fits valid.1.1)
  refine ⟨⟨valid.2.1,access,writable,legal⟩,?_⟩
  obtain ⟨⟨v,j⟩,read⟩ := legal
  have write : ∃ k, writeWindow width h x.path.allocation i rhs = some k := by
    simp [writeWindow,guard,writable,read]
  obtain ⟨k,yes⟩ := write
  obtain ⟨v',data⟩ := (write_exact yes).2
  exact ⟨k,v',yes,data⟩

theorem stored_size {h k target i width rhs v} (step : Stored h k target i width rhs v) (r) :
    (k.shared.objects.lookup r).map (fun x => x.bits.length) =
      (h.shared.objects.lookup r).map (fun x => x.bits.length) := by
  rw [step.lookup]
  split
  · subst r
    rw [step.found]
    exact congrArg some (overwriteSize width v rhs i step.fits)
  · rfl

theorem retained {h k target i width rhs v} (step : Stored h k target i width rhs v)
    (a : AccessPath) :
    (active k a ↔ active h a) ∧
    (selected k a).life (idOf a) = (selected h a).life (idOf a) ∧
    (Production.Authority.CanEnd k a.allocation ↔ Production.Authority.CanEnd h a.allocation) := by
  have preserve := stored_size step (origin a.allocation.base)
  have own : a.allocation.owns k.shared ↔ a.allocation.owns h.shared := by
    have base := stored_size step a.allocation.base
    simp only [Window.owns,step.owners]
    cases x : k.shared.objects.lookup a.allocation.base <;>
      cases y : h.shared.objects.lookup a.allocation.base <;> simp [x,y] at base ⊢
    all_goals grind
  have stable : (active k a ↔ active h a) ∧
      (selected k a).life (idOf a) = (selected h a).life (idOf a) := by
    have mem : idOf a ∈ inventory k ↔ idOf a ∈ inventory h := by
      rw [inventory_iff,inventory_iff]
      simp only [AccessPath.current,step.owners]
      cases x : k.shared.objects.lookup (origin a.allocation.base) <;>
        cases y : h.shared.objects.lookup (origin a.allocation.base) <;> simp [x,y] at preserve ⊢
    simp only [active,Window.present,AccessPath.current,selected,mem,step.owners]
    cases x : k.shared.objects.lookup (origin a.allocation.base) <;>
      cases y : h.shared.objects.lookup (origin a.allocation.base) <;> simp [x,y] at preserve ⊢
    all_goals grind
  exact ⟨stable.1,stable.2,by simp [Production.Authority.CanEnd,own,freeOfLoans,step.loans,step.pins]⟩

-- An intersecting write removes the old pointer representation. A new
-- complete pointer at the same offset may independently restore it.
theorem pointer_effect {h k target i width rhs v} (step : Stored h k target i width rhs v)
    {after} (found : k.shared.objects.lookup target = some after) (j : Nat) (r : Ref) :
    (j,r) ∈ after.references ↔
    ((j,r) ∈ v.references ∧ (rhs.bits.isEmpty ∨ j+width ≤ i ∨ i+rhs.bits.length ≤ j)) ∨
      ∃ off, j = i+off ∧ (off,r) ∈ rhs.references ∧ 0 < width ∧ off+width ≤ rhs.bits.length := by
  rw [step.lookup,ite_eq_left_of_eq_true _ _ (eq_true rfl)] at found
  cases found
  refine ⟨writtenPointer,?_⟩
  rintro (keep | ⟨off,rfl,mem,wide,fit⟩)
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨keep.1,decide_eq_true keep.2⟩)
  · exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨(off,r),mem,by simp [wide,fit]⟩)

theorem byte_effect {h k target i width rhs v} (step : Stored h k target i width rhs v)
    {after} (found : k.shared.objects.lookup target = some after)
    {j : Nat} :
    after.bits[j]? =
      if i ≤ j ∧ j < i + rhs.bits.length then rhs.bits[j-i]? else v.bits[j]? := by
  rw [step.lookup,ite_eq_left_of_eq_true _ _ (eq_true rfl)] at found
  cases found
  have fits := step.fits
  have n : (v.bits.take i).length = i := by rw [List.length_take]; omega
  simp only [overwrite,List.getElem?_append,List.length_append,n]
  by_cases before : j < i
  · simp [before,List.getElem?_take_of_lt,Nat.not_le.mpr before,show j < i+rhs.bits.length by omega]
  by_cases mid : j < i + rhs.bits.length
  · simp [mid,before,Nat.le_of_not_lt before]
  · simp [mid,List.getElem?_drop,Nat.add_sub_of_le (Nat.le_of_not_lt mid)]

end Practical.Storage

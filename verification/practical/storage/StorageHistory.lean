import StorageWrites
import P3GeneralLoanDuration

/- The checker must validate a previously captured place at the time of
   its use. Derive its lifetime through arbitrary finite segments of the
   source machine. Control, choice, and intervening calls are unrestricted.
   No read, write or release is inferred from a successful final exit. -/
namespace Practical.Storage.Trace
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Production.Standard.Flow History
set_option autoImplicit false

abbrev bytes (h : Heap) (r : Ref) :=
  (h.shared.objects.lookup (origin r)).map (fun v => v.bits.length)
abbrev stampAt (h : Heap) (r : Ref) := h.shared.owners.lookup (origin r)

-- The old logical allocation cannot reappear. An in-place transfer
-- leaves its old authority behind the watermark of all later transfers.
def Dead (h : Heap) (a : AccessPath) :=
  a.allocation.base.generation < h.next ∧
  (bytes h a.allocation.base = none ∨
    ∃ t, stampAt h a.allocation.base = some t ∧ ∀ i, a.epoch = some i → i < t)

theorem dead_refuses {h a} (ended : Dead h a) :
    (selected h a).life (idOf a) = .dead ∧ ∀ i n, ¬a.read h i n := by
  have absent : idOf a ∉ inventory h := by
    intro mem
    obtain ⟨current,x,found⟩ := inventory_iff.mp mem
    rcases ended.2 with none | ⟨t,ticket,older⟩
    · simp [bytes,found] at none
    · exact Nat.lt_irrefl t (older t (current.symm.trans ticket))
  refine ⟨by simp [selected,absent],?_⟩
  rintro i n ⟨cur,⟨v,j⟩,read⟩
  obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp read
  exact absent (inventory_iff.mpr ⟨cur,_,found⟩)

inductive Change (h k : Heap) (r : Ref) : Prop → Prop where
  | stayed {ended} : ¬ended → bytes k r = bytes h r → stampAt k r = stampAt h r →
      Change h k r ended
  | removed {ended} : ended → bytes k r = none → Change h k r ended
  | moved {ended} (old : Nat) : ended →
      stampAt h r = some old → stampAt k r = some (old+1) →
      bytes k r = bytes h r → Change h k r ended

theorem transition {h k : Heap} {a : AccessPath} {cut : Prop}
    (before : a.allocation.base.generation < h.next) (le : h.next ≤ k.next)
    (what : Change h k a.allocation.base cut) :
    (Dead h a → Dead k a) ∧
    (active h a → (cut → Dead k a) ∧ (¬cut → active k a)) := by
  have prior := Nat.lt_of_lt_of_le before le
  cases what with
  | removed stop gone =>
    exact ⟨fun _ => ⟨prior,.inl gone⟩,fun _ => ⟨fun _ => ⟨prior,.inl gone⟩,
      fun skip => (skip stop).elim⟩⟩
  | moved t stop old new same =>
    refine ⟨?_,fun act => ⟨fun _ => ⟨prior,.inr ⟨_,new,?_⟩⟩,fun skip => (skip stop).elim⟩⟩
    · intro dead
      refine ⟨prior,?_⟩
      rcases dead.2 with none | ⟨i,current,earlier⟩
      · exact .inl (same.trans none)
      · cases old.symm.trans current
        exact .inr ⟨_,new,fun i e => Nat.lt_succ_of_lt (earlier i e)⟩
    · intro i eq
      cases old.symm.trans (act.1.trans eq)
      exact Nat.lt_succ_self _
  | stayed keep same ticket =>
    constructor
    · intro dead
      exact ⟨prior,by rw [same,ticket]; exact dead.2⟩
    · rintro ⟨cur,v,found,bound⟩
      refine ⟨fun stop => (keep stop).elim,fun _ => ⟨ticket.trans cur,?_⟩⟩
      unfold bytes at same
      rw [found] at same
      cases now : k.shared.objects.lookup (origin a.allocation.base) with
      | none => rw [now] at same; contradiction
      | some x =>
        simp [now] at same
        exact ⟨x,now,by rw [same];exact bound⟩

theorem no_bytes {h : Heap} {r : Ref} (gone : ¬live h.shared r) :
    bytes h r = none := by
  unfold bytes
  cases e : h.shared.objects.lookup (origin r) with
  | none => rfl
  | some v =>
    obtain ⟨l,_,eq,_⟩ := List.lookup_eq_some_iff.mp e
    exact (gone ⟨(origin r,v),by rw [eq];simp,rfl,rfl⟩).elim

theorem different {r x : Ref} (miss : ¬sameAllocation x r) : origin r ≠ x := by
  rintro rfl
  exact miss ⟨rfl,rfl⟩

theorem reissued_frame (h : Heap) {r x : Ref} (miss : ¬sameAllocation x r) (t : Nat) :
    stampAt (reissue h x t) r = stampAt h r := by
  have ne := different miss
  have filter (xs : List (Ref × Nat)) :
      (xs.filter (fun y => y.1 != x)).lookup (origin r) = xs.lookup (origin r) := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      by_cases coin : y.1 = x
      · rw [List.filter_cons_of_neg (by simp [coin])]
        simpa only [List.lookup,coin,beq_eq_false_iff_ne.mpr ne] using ih
      · rw [List.filter_cons_of_pos (by simp [coin])]
        simp only [List.lookup,ih]
  simp only [stampAt,reissue,List.lookup,beq_eq_false_iff_ne.mpr ne]
  exact filter _

theorem stored_fresh {h k : Heap} {width w i rhs} (fresh : Fresh h)
    (put : writeWindow width h w i rhs = some k) : Fresh k := by
  unfold writeWindow at put
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp put
  obtain ⟨⟨v,j⟩,_,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  intro x mem
  obtain ⟨y,inside,eq⟩ := List.mem_map.mp mem
  have bound := fresh y inside
  split at eq
  · rename_i same
    cases eq
    rw [beq_iff_eq.mp same] at bound
    exact bound
  · cases eq; exact bound

-- One simulation step, with no assumption of the desired post-state.
theorem step {m : Machine} {q : Config m} {e : Move m} {locate : Resolve m}
    (tried : Tried m q e) (allowed : ∀ a, e.access = some a → Vetting.legal q.1 a)
    (fresh : Fresh q.1) {r : Ref} (before : r.generation < q.1.next) :
    Fresh e.after.1 ∧ q.1.next ≤ e.after.1.next ∧
    Change q.1 e.after.1 r (ends r (row locate q e)) := by
  obtain ⟨n,tried⟩ := tried
  unfold perform at tried
  cases inst : m.next q.2 n <;> rw [inst] at tried <;> cases tried
  case allocate p slot ticket contents next =>
    have frame := allocated_frame before slot ticket contents
    exact ⟨(claimFresh fresh slot ticket contents).1,Nat.le_succ _,
      .stayed (by simp [ends,row]) (congrArg (Option.map (fun v : Value => v.bits.length))
        frame.1) frame.2⟩
  case store p w i rhs next =>
    change Fresh (writeWindow m.pointerBytes q.fst w i rhs |>.getD q.fst) ∧ _
    cases put : writeWindow m.pointerBytes q.1 w i rhs with
    | none =>
      simp only [Option.getD_none]
      exact ⟨fresh,Nat.le_refl _,.stayed (by simp [ends,row]) rfl rfl⟩
    | some k =>
      obtain ⟨_,stored⟩ := (write_exact put).2
      simp only [Option.getD_some]
      exact ⟨stored_fresh fresh put,Nat.le_of_eq stored.watermark.symm,.stayed (by simp [ends,row])
        (stored_size stored _) (by simp [stampAt,stored.owners])⟩
  case release p w next =>
    have ready : Production.Authority.CanEnd q.1 w := allowed (.release w) rfl
    have after : Fresh (retire q.1 w.base) := fun y mem => fresh _ (List.mem_filter.mp mem).1
    refine ⟨after,Nat.le_refl _,?_⟩
    by_cases same : sameAllocation w.base r
    · exact .removed ⟨w,same,.inl rfl⟩
        (no_bytes (Production.Authority.revoked fresh (.release ready) same))
    · have frame := retired_frame (r := r) q.1 (s := w.base)
        (fun s => same ⟨s.1.symm,s.2.symm⟩)
      exact .stayed (by simpa [ends,row] using same)
        (congrArg (Option.map (fun v : Value => v.bits.length)) frame.1) frame.2
  case relocate p w slot ticket contents next =>
    have ready : Production.Authority.CanEnd q.1 w := allowed (.relocate w) rfl
    have delta : Production.Authority.End q.1 w (replaceBlock q.1 w.base slot ticket contents).2 :=
      .relocate ready slot ticket contents
    have less : Fresh (retire q.1 w.base) := fun y mem => fresh _ (List.mem_filter.mp mem).1
    refine ⟨(claimFresh less slot ticket contents).1,Nat.le_succ _,?_⟩
    by_cases same : sameAllocation w.base r
    · exact .removed ⟨w,same,.inr (.inr rfl)⟩ (no_bytes (Production.Authority.revoked fresh delta same))
    · have frame := end_frame delta (fun s => same ⟨s.1.symm,s.2.symm⟩) before
      exact .stayed (by simpa [ends,row] using same)
        (congrArg (Option.map (fun v : Value => v.bits.length)) frame.1) frame.2
  case transfer p w next =>
    have ready : Production.Authority.CanEnd q.1 w := allowed (.transfer w) rfl
    obtain ⟨t,owner,held⟩ := ready.1.2.2.1
    refine ⟨fresh,Nat.le_refl _,?_⟩
    by_cases same : sameAllocation w.base r
    · have base : origin r = w.base :=
        (show origin r = origin w.base by simp [origin,same.1,same.2]).trans (root_eq ready.1)
      exact .moved t ⟨w,same,.inr (.inl rfl)⟩
        (by rw [stampAt,base]; exact held)
        (by simp [stampAt,base,reissue,owner]) rfl
    · exact .stayed (by simpa [ends,row] using same) rfl (reissued_frame _ same _)
  all_goals exact ⟨fresh,Nat.le_refl _,.stayed (by simp [ends,row]) rfl rfl⟩

end Practical.Storage.Trace

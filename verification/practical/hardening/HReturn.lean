import HExecution

namespace Practical.Hardening.Returns
open Practical.Hardening.Execution Practical.Hardening.Storage
open Practical.Hardening.Dispatch Practical.Hardening.Summary
set_option autoImplicit false

-- One normal path, in resolved header-cell coordinates. Result positions
-- are the caller's normalized destinations. Scalar positions do not bind
-- buffer headers. The caller may also use preexisting cells and aliases.
structure Path where
  body : List Op
  pending : List Action
  output : Slots
  caller : List Action
  send : Slots

def snapshot (s : State) (cells : Slots) := cells.map (Option.map s.slot)

def start (s : State) (p : Path) := run s p.body
def saved (s : State) (p : Path) := snapshot (start s p) p.output
def unwound (s : State) (p : Path) := p.pending.reverse.foldl step (start s p)

-- Results are saved before late cleanup. Restore the caller's other cells,
-- carrying the heap (including the fresh frontier) across the return.
def resumed (s : State) (p : Path) : State :=
  { unwound s p with slot := fun i => ((saved s p)[i]?.join).getD (s.slot i) }

def last (s : State) (p : Path) := p.caller.foldl step (resumed s p)
def sent (s : State) (p : Path) := snapshot (last s p) p.send

-- A caller replacement ends the original generation. Its successor is
-- checked separately and cannot pay an obligation on that original.
def record (s : State) (p : Path) : Exit where
  firstFresh := s.next
  start := start s p
  pending := p.pending
  result := saved s p
  released := (retiredBy (resumed s p) p.caller).filter (· < (unwound s p).next)
  forwarded := (owners (sent s p)).filter (· < (unwound s p).next)

def covered (n : Nat) (t : State) (xs : Slots) :=
  (List.range t.next).all fun o => decide (o < n) || !t.live o || decide (o ∈ owners xs)

def inspect (s : State) (p : Path) :=
  scan s.next s p.body &&
  scan s.next (start s p) (p.pending.reverse.map Op.use) &&
  (owners (saved s p)).all (start s p).live &&
  covered s.next (unwound s p) (saved s p) &&
  scan s.next (resumed s p) (p.caller.map Op.use) &&
  valid s.next (p.send.map Option.isSome) (sent s p) &&
  (owners (sent s p)).all (last s p).live &&
  covered s.next (last s p) (sent s p)

def Exact (n : Nat) (t : State) (xs : Slots) :=
  (owners xs).Nodup ∧ ∀ o, o ∈ owners xs ↔ n ≤ o ∧ t.live o

theorem survivors {n t xs shape} (ok : Valid t) (layout : valid n shape xs)
    (live : (owners xs).all t.live) (all : covered n t xs) : Exact n t xs := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at layout
  refine ⟨layout.1.2,fun o => ⟨fun h => ⟨layout.2 o h,List.all_eq_true.mp live o h⟩,?_⟩⟩
  rintro ⟨lo,yes⟩
  have found := List.all_eq_true.mp all o (List.mem_range.mpr (ok.2 o yes))
  simpa [Nat.not_lt.mpr lo,yes] using found

theorem restore {s p} (ok : Valid s) (kept : protects s.next s (unwound s p))
    (live : ∀ o ∈ owners (saved s p), (unwound s p).live o) :
    protects s.next s (resumed s p) := by
  refine ⟨kept.1,⟨?_,kept.2.1.2⟩,kept.2.2⟩
  intro i
  have old := Nat.lt_of_lt_of_le (ok.1 i) kept.1
  simp only [resumed]
  cases h : (saved s p)[i]? with
  | none => exact old
  | some item =>
    cases item with
    | none => exact old
    | some o =>
      have mem : some o ∈ saved s p := List.mem_of_getElem? h
      exact kept.2.1.2 o (live o (List.mem_filterMap.mpr ⟨some o,mem,rfl⟩))

def Sound (s : State) (p : Path) (shape : List Bool) :=
  Safe s.next s p.body ∧
  Safe s.next (start s p) (p.pending.reverse.map Op.use) ∧
  Safe s.next (resumed s p) (p.caller.map Op.use) ∧
  protects s.next s (unwound s p) ∧ protects s.next s (last s p) ∧
  (saved s p).map Option.isSome = shape ∧
  (∀ o ∈ owners (saved s p), (start s p).live o) ∧
  Exact s.next (unwound s p) (saved s p) ∧ Exact s.next (last s p) (sent s p) ∧
  ((record s p).released ++ (record s p).forwarded).Nodup ∧
  ∀ o ∈ owners (saved s p),
    (o ∈ (record s p).released ↔ (last s p).live o = false) ∧
    (o ∈ (record s p).forwarded ↔ (last s p).live o)

-- Obtain the permutation from the transitions, without assuming paid or
-- even receiving a list of releases from the caller.
theorem balance {s p} (back : protects s.next s (resumed s p))
    (pass : scan s.next (resumed s p) (p.caller.map Op.use))
    (here : Exact s.next (unwound s p) (saved s p))
    (there : Exact s.next (last s p) (sent s p)) :
    paid (saved s p) (record s p).released (record s p).forwarded := by
  obtain ⟨distinct,hits⟩ := retirements back.2.1 back.1 pass
  have release (o) : o ∈ (record s p).released ↔
      o ∈ owners (saved s p) ∧ (last s p).live o = false := by
    simp only [record,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨mem,lt⟩
      obtain ⟨lo,was⟩ := hits o mem
      exact ⟨(here.2 o).mpr ⟨lo,was lt⟩,(death (s := resumed s p) lt (was lt) p.caller).mp mem⟩
    · rintro ⟨mem,gone⟩
      have was : (resumed s p).live o := ((here.2 o).mp mem).2
      have lt := back.2.1.2 o was
      exact ⟨(death lt was p.caller).mpr gone,lt⟩
  have forward (o) : o ∈ (record s p).forwarded ↔
      o ∈ owners (saved s p) ∧ (last s p).live o := by
    simp only [record,List.mem_filter,decide_eq_true_eq,there.2,here.2]
    constructor
    · rintro ⟨⟨lo,alive⟩,lt⟩
      refine ⟨⟨lo,?_⟩,alive⟩
      cases h : (unwound s p).live o with
      | true => rfl
      | false =>
        have dead : (last s p).live o = false :=
          (noRevival (resumed s p) o lt h p.caller).2
        simp [dead] at alive
    · rintro ⟨⟨lo,alive⟩,now⟩
      exact ⟨⟨lo,now⟩,back.2.1.2 _ alive⟩
  have unique : ((record s p).released ++ (record s p).forwarded).Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.sublist (List.filter_sublist) distinct,
      List.Nodup.sublist (List.filter_sublist) there.1,?_⟩
    rintro o rel _ fwd rfl
    exact Bool.false_ne_true (((release _).mp rel).2.symm.trans ((forward _).mp fwd).2)
  apply decide_eq_true
  apply (List.perm_ext_iff_of_nodup unique here.1).mpr
  intro o
  rw [List.mem_append,release,forward]
  cases (last s p).live o <;> simp

theorem derive {s p shape} (ok : Valid s) (pre : inspect s p)
    (layout : valid s.next shape (saved s p))
    (live : ∀ o ∈ owners (saved s p), (unwound s p).live o) :
    Sound s p shape ∧ paid (saved s p) (record s p).released (record s p).forwarded := by
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at pre
  obtain ⟨⟨⟨⟨⟨⟨⟨body,late⟩,before⟩,locals⟩,caller⟩,finalLayout⟩,alive⟩,remaining⟩ := pre
  have entry : protects s.next s (start s p) := frame (Nat.le_refl _) ok body
  have exit := frame entry.1 entry.2.1 late
  rw [actionRun] at exit
  have kept : protects s.next s (unwound s p) := trans entry exit
  have back := restore ok kept live
  have tail := frame back.1 back.2.1 caller
  rw [actionRun] at tail
  have post : protects s.next s (last s p) := trans back tail
  have all := survivors kept.2.1 layout (List.all_eq_true.mpr live) locals
  have rest := survivors post.2.1 finalLayout (List.all_eq_true.mpr alive) remaining
  have done := balance back caller all rest
  refine ⟨?_,done⟩
  have nodup := (custody layout done).1
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at layout
  refine ⟨safePrefix body,safePrefix late,safePrefix caller,kept,post,layout.1.1,
    before,all,rest,nodup,?_⟩
  intro o h
  have lt := kept.2.1.2 o (live o h)
  have endsHere := death (s := resumed s p) lt (live o h) p.caller
  simp only [record,List.mem_filter,decide_eq_true_eq,lt,and_true]
  exact ⟨endsHere,(rest.2 o).trans (and_iff_right ((all.2 o).mp h).1)⟩

theorem sound {s p shape} (ok : Valid s) (pre : inspect s p)
    (pass : acceptable shape (record s p)) : Sound s p shape := by
  simp only [acceptable,Bool.and_eq_true] at pass
  have live : ∀ o ∈ owners (saved s p), (unwound s p).live o :=
    fun o h => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pass.1.2 o h)).2
  exact (derive ok pre pass.1.1.2 live).1

end Practical.Hardening.Returns

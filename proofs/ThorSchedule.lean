import ThorWorkers

/- A lane is the observable sequence on one work record. The scheduler
   deliberately allows more interleavings than the native coordinator.
   Callback termination and the OS completing each successful start/join
   are external. A lane step is one completed operation, never a tick. -/
namespace ThorSchedule
open ThorParallel

abbrev Bank (α : Type) := List (List α)

inductive Step : Bank α → α → Bank α → Prop where
  | take (pre post : Bank α) (x : α) (xs : List α) :
      Step (pre ++ (x :: xs) :: post) x (pre ++ xs :: post)

def Stopped (q : Bank α) := ∀ x t, ¬ Step q x t

theorem progress {q : Bank α} (stuck : Stopped q) : q.flatten = [] := by
  induction q with
  | nil => rfl
  | cons l q ih =>
    cases l with
    | cons x xs => exact absurd (.take [] q x xs) (stuck _ _)
    | nil =>
      apply ih
      intro x r h
      cases h with
      | take pre post x xs => exact stuck _ _ (.take ([] :: pre) post x xs)

theorem account {q r : Bank α} {x : α} (s : Step q x r) :
    q.flatten.Perm (x :: r.flatten) := by
  cases s
  simp only [List.flatten_append,List.flatten_cons,List.cons_append]
  exact List.perm_middle

theorem decreases {q r : Bank α} {x : α} (s : Step q x r) :
    r.flatten.length < q.flatten.length := by
  rw [(account s).length_eq,List.length_cons]
  omega

theorem terminates (α : Type) :
    WellFounded (fun (r q : Bank α) => ∃ x, Step q x r) :=
  Subrelation.wf (fun h => decreases h.choose_spec)
    (measure (fun q : Bank α => q.flatten.length)).wf

inductive Run : Bank α → List α → Prop where
  | stop {q} : Stopped q → Run q []
  | more {q x r log} : Step q x r → Run r log → Run q (x :: log)

-- The universal result is nonvacuous even for the empty bank.
theorem possible (q : Bank α) : ∃ log, Run q log := by
  induction q using (terminates α).induction with
  | h q ih =>
    by_cases h : ∃ t x, Step q x t
    · obtain ⟨t,x,step⟩ := h
      obtain ⟨log,run⟩ := ih t ⟨x,step⟩
      exact ⟨x::log,.more step run⟩
    · exact ⟨[],.stop (fun x t s => h ⟨t,x,s⟩)⟩

theorem drain {q : Bank α} {log : List α} (run : Run q log) :
    log.Perm q.flatten ∧ ∀ lane ∈ q, lane.Sublist log := by
  induction run with
  | stop h =>
    refine ⟨by rw [progress h],?_⟩
    intro lane mem
    have empty := List.flatten_eq_nil_iff.mp (progress h) lane mem
    simp [empty]
  | more h _ ih =>
    refine ⟨(.trans (.cons _ ih.1) (account h).symm),?_⟩
    intro lane mem
    cases h with
    | take pre post x xs =>
      simp only [List.mem_append,List.mem_cons] at mem
      rcases mem with a | rfl | a
      · exact .cons _ (ih.2 lane (by simp [a]))
      · exact .cons_cons _ (ih.2 xs (by simp))
      · exact .cons _ (ih.2 lane (by simp [a]))

-- A finite witness specifies a lane number and observed event at each step.
def replay [DecidableEq α] (q : Bank α) : List (Nat × α) → Bool
  | [] => q.flatten.isEmpty
  | (i,e) :: rest =>
    match q.drop i with
    | (x :: xs) :: post => decide (e = x) && replay (q.take i ++ xs :: post) rest
    | _ => false

theorem replay_sound [DecidableEq α] (q : Bank α) (xs : List (Nat × α))
    (ok : replay q xs) : Run q (xs.map Prod.snd) := by
  induction xs generalizing q with
  | nil =>
    apply Run.stop
    simp only [replay,List.isEmpty_iff] at ok
    intro x r h
    have d := decreases h
    rw [ok] at d
    exact Nat.not_lt_zero _ d
  | cons a rest ih =>
    obtain ⟨i,e⟩ := a
    rw [replay] at ok
    split at ok
    · rename_i x tail post h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨rfl,restOk⟩ := ok
      have eq := List.take_append_drop i q
      rw [h] at eq
      apply Run.more _ (ih _ restOk)
      have step := Step.take (q.take i) post e tail
      rw [eq] at step
      exact step
    · contradiction

inductive Op where
  | start | job (index : Nat) | join | destroy | retire
  deriving DecidableEq, Repr
abbrev Entry := Nat × Op

def indices (n w i : Nat) := List.range' (cut n w i) (cut n w (i+1) - cut n w i)

def lane (n w i : Nat) (spawned : Bool) : List Entry :=
  (if spawned then [(i,.start)] else []) ++
  (indices n w i).map (fun j => (i,.job j)) ++
  (if spawned then [(i,.join),(i,.destroy)] else []) ++ [(i,.retire)]

def pool (n w : Nat) (tasks : Bool) (created : Nat → Bool) : Bank Entry :=
  (List.range w).map (fun i => lane n w i (remote tasks created i))

def index : Entry → Option Nat
  | (_,.job j) => some j
  | _ => none

theorem chunk (n w i : Nat) (b : Bool) : (lane n w i b).filterMap index = indices n w i := by
  have h (l : List Nat) : (l.map (fun j => (i,Op.job j))).filterMap index = l := by
    induction l <;> simp_all [index]
  cases b <;> simp only [lane,Bool.false_eq_true,ite_true,ite_false,List.filterMap_append,h] <;>
    simp only [List.filterMap_cons,List.filterMap_nil,index,List.nil_append,List.append_nil]

theorem prefix_jobs (n w k : Nat) (tasks : Bool) (created : Nat → Bool) :
    (((List.range k).map (fun i => lane n w i (remote tasks created i))).flatten.filterMap index)
      = List.range' 0 (cut n w k) := by
  induction k with
  | zero => simp [cut]
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,List.filterMap_append,ih]
    simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,chunk]
    have le := monotone n w i (i+1) (by omega)
    have h := List.range'_append (s := 0) (m := cut n w i)
      (n := cut n w (i+1) - cut n w i) (step := 1)
    simpa only [Nat.one_mul,Nat.zero_add,Nat.add_sub_of_le le,indices] using h

theorem scheduled {n w : Nat} {r c : Int} {t d s tasks : Bool} {created : Nat → Bool}
    {log : List Entry} (hw : workers n r c t d s = some w)
    (run : Run (pool n w tasks created) log) :
    (log.filterMap index).Perm (List.range n) ∧
    ∀ i < w, (lane n w i (remote tasks created i)).Sublist log := by
  obtain ⟨all, each⟩ := drain run
  have eq : cut n w w = n := by
    by_cases h : w = 0
    · have hn := (count_bounds n w r c t d s hw).2.2.mp h
      simp [h,hn,cut]
    · exact finish n w (by omega)
  refine ⟨?_, fun i hi => each _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)⟩
  have h := all.filterMap index
  unfold pool at h
  rwa [prefix_jobs,eq,← List.range_eq_range'] at h

theorem outputs (rows : Nat → α) {n w : Nat} {r c : Int} {t d s tasks : Bool}
    {created : Nat → Bool} {log : List Entry} (hw : workers n r c t d s = some w)
    (run : Run (pool n w tasks created) log) :
    (log.filterMap index).Nodup ∧ (List.range n).map (ThorWorkers.place rows (log.filterMap index)) =
      ((List.range n).map rows).map some :=
  ThorWorkers.in_order rows _ n (scheduled hw run).1

-- A lane cannot observe an extra join, stale event, or another lane's
-- callback. The sublist fact alone would not exclude those interferences.
def onLane (i : Nat) (e : Entry) := e.1 == i

theorem project (n w i j : Nat) (b : Bool) :
    (lane n w j b).filter (onLane i) = if j = i then lane n w j b else [] := by
  have same : ∀ e ∈ lane n w j b, e.1 = j := by
    intro e he
    cases b <;> simp [lane] at he <;> grind
  split
  · apply List.filter_eq_self.mpr
    intro e he
    simp [onLane,same e he, *]
  · apply List.filter_eq_nil_iff.mpr
    intro e he
    simp [onLane, *]

theorem local_history {n w tasks created log}
    (run : Run (pool n w tasks created) log) (i : Nat) (hi : i < w) :
    log.filter (onLane i) = lane n w i (remote tasks created i) := by
  let f := fun j => lane n w j (remote tasks created j)
  have segment (m : Nat) :
      (((List.range m).map f).flatten.filter (onLane i)) = if i < m then f i else [] := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.flatten_append,List.filter_append,ih]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      simp only [f,project]
      split <;> split <;> split <;> first | omega | simp_all
  obtain ⟨perm,each⟩ := drain run
  have le := (each (f i) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)).filter (onLane i)
  have hl := (perm.filter (onLane i)).length_eq
  have eq : (pool n w tasks created).flatten.filter (onLane i) = f i := by
    simpa only [hi,ite_true,pool,f] using segment w
  rw [eq] at hl
  dsimp [f] at le
  simp only [project,ite_true] at le
  exact (le.eq_of_length hl.symm).symm

theorem jobs (n w i j : Nat) (hi : i < w) : j ∈ indices n w i ↔ owns n w i j := by
  simp only [indices,List.mem_range',Nat.one_mul,owns]
  constructor
  · rintro ⟨k,hk,rfl⟩
    omega
  · intro h
    exact ⟨j-cut n w i,by omega,by omega⟩

end ThorSchedule

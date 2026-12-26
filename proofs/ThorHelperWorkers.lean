import ThorHelperEffects
import ThorSchedule
import VetWorkers

/- Normalize allocation outcomes before dispatch. A task-table failure
   changes placement only. A work-table failure also changes the partition.
   Rows are independent jobs (including disjoint action footprints). -/
namespace ThorHelperWorkers
open ThorParallel ThorSchedule
open ThorHelperEffects (Receipt supplied)
variable {A : Type}

structure Storage where
  bytes : Nat
  reply : Receipt
  deriving DecidableEq

structure Request where
  count : Nat
  requested : Int
  cores : Int
  threads : Bool
  nested : Bool
  limit : Nat
  result : Option Storage
  work : Storage
  tasks : Storage
  created : Nat → Bool

def count (r : Request) := workers r.count r.requested r.cores r.threads r.nested true
def output (r : Request) := r.result.all (fun s => supplied r.limit s.bytes r.count s.reply)
def descriptors (r : Request) (n : Nat) := supplied r.limit r.work.bytes n r.work.reply
def pending (r : Request) (w : Nat) := w > 1 && supplied r.limit r.tasks.bytes (w-1) r.tasks.reply

def dispatch (r : Request) : Option Nat := do
  let n ← count r
  if !output r then none
  else if n = 0 || descriptors r n then some n else some 1

theorem planned {r n} (c : count r = some n) :
    dispatch r = if output r then workers r.count r.requested r.cores r.threads r.nested
      (descriptors r n) else none := by
  unfold dispatch
  rw [c]
  simp only [Option.bind_eq_bind,Option.bind_some]
  cases space : descriptors r n
  · have v := count_bounds _ _ _ _ _ _ _ c
    cases output r <;> simp [workers,Int.not_lt.mpr v.1,← v.2.2]
    split <;> simp_all
  · rw [show workers r.count r.requested r.cores r.threads r.nested true = some n from c]
    cases output r <;> simp

theorem accepted {r w} (h : dispatch r = some w) :
    output r ∧ ∃ space, workers r.count r.requested r.cores r.threads r.nested space = some w := by
  cases e : count r with
  | none => simp [dispatch,e] at h
  | some n =>
    rw [planned e] at h
    split at h
    · exact ⟨by assumption,_,h⟩
    · contradiction

def bank (r : Request) (w : Nat) := pool r.count w (pending r w) r.created

def collect (n : Nat) (rows : Nat → A) (log : List Entry) :=
  (List.range n).map (ThorWorkers.place rows (log.filterMap index))

theorem execution (rows : Nat → A) {r w log}
    (h : dispatch r = some w) (run : Run (bank r w) log) :
    output r ∧ (log.filterMap index).Perm (List.range r.count) ∧
    (log.filterMap index).Nodup ∧
    collect r.count rows log = ((List.range r.count).map rows).map some ∧
    ∀ i < w, log.filter (onLane i) = lane r.count w i (remote (pending r w) r.created i) := by
  obtain ⟨ok,s,hw⟩ := accepted h
  obtain ⟨once,order⟩ := outputs rows hw run
  exact ⟨ok,(scheduled hw run).1,once,order,local_history run⟩

theorem isolated {r w j c} (h : dispatch r = some w) (hj : j < r.count)
    (p : ThorWorkers.admit c) :
    c.output ∉ c.shared ∧ c.privateScratch ∧ ¬c.borrowsEscape ∧
    ∃ i, owns r.count w i j ∧ (∀ k, owns r.count w k j → k = i) ∧
      ThorWorkers.history (pending r w) r.created i = ThorWorkers.protocol (remote (pending r w) r.created i) ∧
      (ThorWorkers.history (pending r w) r.created i).count .run = 1 := by
  obtain ⟨_,_,hw⟩ := accepted h
  exact ThorWorkers.completion _ _ _ _ _ _ _ _ _ _ _ p hw hj

-- Completion does not require an available OS worker, even for every
-- nonempty lane. The protocol still needs the callbacks to return.
theorem progress {r w} (h : dispatch r = some w) (rows : Nat → A) :
    ∃ log, Run (bank r w) log ∧ collect r.count rows log = ((List.range r.count).map rows).map some := by
  obtain ⟨log,run⟩ := possible (bank r w)
  exact ⟨_,run,(execution rows h run).2.2.2.1⟩


-- A receipt is for an exact count. Refusal can never authorize a
-- partial table, even when the allocator returns no error code.
theorem noPartial {r w s} (h : dispatch r = some w) (v : r.result = some s) :
    s.reply.count = r.count ∧ s.reply.failed = false ∧ r.count*s.bytes ≤ r.limit := by
  have p := (accepted h).1
  simp [output,v,ThorHelperEffects.usable] at p
  exact ⟨p.2.2.2,p.2.2.1,p.2.1⟩

def Independent (action : A → Nat → A) :=
  ∀ a i j, i ≠ j → action (action a i) j = action (action a j) i

theorem commute {xs ys : List Nat} {action : A → Nat → A} (h : Independent action)
    (p : xs.Perm ys) (a) : xs.foldl action a = ys.foldl action a := by
  induction p generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap i j xs =>
    by_cases e : j = i
    · subst j; rfl
    · simp only [List.foldl_cons,h a j i e]
  | trans _ _ l r => exact (l _).trans (r _)

theorem actions {r w log} (h : dispatch r = some w) (run : Run (bank r w) log)
    {action : A → Nat → A} (sep : Independent action) (a) :
    (log.filterMap index).foldl action a = (List.range r.count).foldl action a :=
  commute sep (execution id h run).2.1 a

-- Slot separation implies independence for arbitrary slot-local writes.
def write (slots : Nat → Nat) (f : Nat → A → A) (heap : Nat → A) (i j : Nat) :=
  if j = slots i then f i (heap j) else heap j

theorem disjoint {slots : Nat → Nat} (sep : ∀ i j, slots i = slots j → i = j)
    (f : Nat → A → A) : Independent (write slots f) := by
  intro a i j ne
  funext k
  have h := mt (sep i j) ne
  unfold write
  split <;> split <;> simp_all

theorem retired {r w log} (h : dispatch r = some w) (run : Run (bank r w) log)
    {js t ks} (active : VetWorkers.active t js)
    (rest : VetWorkers.LoanTrace (VetWorkers.close js t) ks) :
    (log.filterMap index).Perm (List.range r.count) ∧ VetWorkers.Retired t ks :=
  ⟨(execution id h run).2.1,VetWorkers.ticket_stays_closed (VetWorkers.retire_ticket active) rest⟩

end ThorHelperWorkers

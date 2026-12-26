import ThorDuties
import VetWorkers
import VetTickets

namespace ThorChecks
open ThorDuties

-- A missing lexical setting inherits. Global disable flags still
-- dominate a local request to re-enable checking. This is the ordinary
-- profile without file features such as force-type-assert.
structure Policy where
  assertions : Bool := true
  bounds : Bool := true
  types : Bool := true
  deriving Repr, DecidableEq

structure Override where
  bounds : Option Bool := none
  types : Option Bool := none
  deriving Repr

def applyScope (p : Policy) (s : Override) : Policy :=
  ⟨p.assertions,s.bounds.getD p.bounds,s.types.getD p.types⟩

def limit (flags scope : Policy) : Policy :=
  ⟨flags.assertions, flags.bounds && scope.bounds, flags.types && scope.types⟩

def effective (flags : Policy) (file proc stmt : Override) :=
  limit flags (applyScope (applyScope (applyScope flags file) proc) stmt)

theorem inherited (p f d s) :
    effective p f d s =
    ⟨p.assertions,p.bounds && s.bounds.getD (d.bounds.getD (f.bounds.getD p.bounds)),
      p.types && s.types.getD (d.types.getD (f.types.getD p.types))⟩ := rfl

-- Edges of the resolved may-execute graph. Only the language assertion
-- primitive (condition AND message) is elidable, never an ordinary call.
inductive Site where
  | required | assertion | typeOnly
  deriving Repr
def runs (p : Policy) : Site → Bool
  | .required => true
  | .assertion => p.assertions
  | .typeOnly => false

structure Node where
  costs : List Site
  edges : List (Site × Nat)

def localFree (p : Policy) (region : List Nat) (n : Node) :=
  !n.costs.any (runs p) && n.edges.all fun e => !(runs p e.1) || region.contains e.2

-- A finite closed region, also valid for mutually recursive procedures.
def noAlloc (p : Policy) (nodes : List Node) (region : List Nat) (root : Nat) :=
  region.contains root && region.all fun i => nodes[i]?.any (localFree p region)

inductive Reaches (p : Policy) (nodes : List Node) (root : Nat) : Nat → Prop
  | start : Reaches p nodes root root
  | call {i n k j} : Reaches p nodes root i → nodes[i]? = some n →
      (k,j) ∈ n.edges → runs p k → Reaches p nodes root j

theorem reachable {p nodes region root i} (checked : noAlloc p nodes region root = true)
    (reach : Reaches p nodes root i) :
    ∃ n, nodes[i]? = some n ∧ localFree p region n = true := by
  simp [noAlloc,List.all_eq_true] at checked
  have visit (j) (mem : j ∈ region) : ∃ n, nodes[j]? = some n ∧ localFree p region n = true := by
    have v := checked.2 j mem
    cases h : nodes[j]? <;> simp [h] at v ⊢
    exact v
  induction reach with
  | start => exact visit _ checked.1
  | call prev info mem run ih =>
    obtain ⟨n,h,ok⟩ := ih
    rw [h] at info
    cases info
    simp only [localFree,Bool.and_eq_true] at ok
    have step := List.all_eq_true.mp ok.2 _ mem
    exact visit _ (by simpa [run] using step)

theorem allocation_free {p nodes region root i n site}
    (checked : noAlloc p nodes region root = true) (reach : Reaches p nodes root i)
    (node : nodes[i]? = some n) (cost : site ∈ n.costs) : runs p site = false := by
  obtain ⟨_,same,h⟩ := reachable checked reach
  rw [node] at same
  cases same
  simp [localFree] at h
  exact h.1 _ cost

-- Each scheduled task has one identity. A second wait or an unsuccessful
-- submission cannot discharge a different job.
open VetWorkers in
inductive Task where
  | start (key origin : Nat) (write moves drains mutates : Bool)
  | access (origin : Nat) (write : Bool)
  | wait (key : Nat)
  deriving Repr

open VetWorkers in
def advance (js : List Job) : Task → Option (List Job)
  | .start key r w m d changed => do
    guard (!js.any (·.token == key) && callback m d changed (!w) && allows r w js)
    return ⟨key,r,w,false⟩::js
  | .access r w => do guard (allows r w js); return js
  | .wait key => do guard (js.any fun j => j.token == key && !j.joined); return close js key

open VetWorkers in
theorem task_step {js op next} (old : Safe js) (ok : advance js op = some next) :
    Safe next := by
  cases op <;> simp [advance,guard,Option.bind_eq_some_iff] at ok
  · obtain ⟨⟨_,allowed⟩,rfl⟩ := ok
    exact start_safe _ old allowed.2
  · exact ok.2 ▸ old
  · obtain ⟨_,rfl⟩ := ok
    exact close_safe _ old

open VetWorkers in
def workers (js : List Job) : List Task → Bool
  | [] => js.all (·.joined)
  | op::ops => (advance js op).any fun next => workers next ops

open VetWorkers in
theorem joined {js ops} (old : Safe js) (ok : workers js ops = true) :
    ∃ final, List.foldlM advance js ops = some final ∧ Safe final ∧
      ∀ j ∈ final, j.joined = true := by
  induction ops generalizing js with
  | nil => exact ⟨js,rfl,old,List.all_eq_true.mp ok⟩
  | cons op ops ih =>
    cases h : advance js op with
    | none => simp [workers,h] at ok
    | some next =>
      simpa [List.foldlM,h] using ih (task_step old h) (by simpa [workers,h] using ok)

-- Invalid operations in the runtime ticket model are no-ops. For static
-- replay they must instead reject the trace, even if the final count is zero.
open VetTickets
inductive Op where
  | issue (t : Ticket) (kind : Kind)
  | close (t : Ticket)
  | access (t : Ticket) (write : Bool)
  deriving Repr

def event : Op → Option Event
  | .issue t k => some (.acquire t k)
  | .close t => some (.release t)
  | .access .. => none

def legal (b : Book) : Op → Bool
  | .issue t k => allowed b t k
  | .close t => b.active.contains t
  | .access t w => b.active.contains t && (t.kind == .write || (!w && t.kind == .read))

def tickets (b : Book) : List Op → Bool
  | [] => b.active.isEmpty
  | op::ops => legal b op && tickets (play b (event op).toList) ops

theorem closed {b ops} (ok : tickets b ops = true) :
    (play b (ops.filterMap event)).active = [] := by
  induction ops generalizing b with
  | nil => simpa [tickets,play] using ok
  | cons op ops ih =>
    simp only [tickets,Bool.and_eq_true] at ok
    have tail := ih ok.2
    cases op <;> simpa [play,List.filterMap_cons,event] using tail

theorem destruction {ops} (ok : tickets initial ops = true) :
    Valid (play initial (ops.filterMap event)) ∧
    destructions initial (ops.filterMap event) = 1 := by
  obtain ⟨v,_,h⟩ := account initial (ops.filterMap event) initial_valid
  refine ⟨v,?_⟩
  have fin := closed ok
  simp [VetOwnership.pinned,Book.cell,Book.count,fin] at h
  exact h

end ThorChecks

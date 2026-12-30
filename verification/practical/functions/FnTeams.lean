import FnConsensus
import CallPool
import P3GeneralSourcePMapTeam

namespace Practical.CheckedFn.Teams
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open Practical.Cleanup Program Practical.Calls Workers
open Flow History Safety History.SourcePlace.Calls.Replay
set_option autoImplicit false

-- A separate entry for independent read-only jobs. Registration fixes
-- the input and the selected specialization for each job. The scheduler
-- can send any remaining job remotely or locally after a launch failure.
structure Team where
  cat : Graph.Catalog Activation.Code
  jobs : Pool.Registry
  count : Nat

structure State where
  todo : List Nat
  pool : Pool.State

def start (t : Team) (h : Heap) : State := ⟨List.range t.count,⟨[],h,[]⟩⟩

-- Generate the agenda before checking any candidate. A failed check
-- must not remove an interleaving. Workers retire as units here. The
-- dispatch check at send still covers all internal callback branches.
def options (s : State) : List Pool.Event :=
  (s.todo.flatMap fun j => [.send j .remote,.send j .inlineHere]) ++
    (s.pool.active.map fun a => .finish a.job (fun _ => 0))

def step (t : Team) (s : State) (e : Pool.Event) : Option State := do
  let q ← Pool.step t.cat t.jobs s.pool e
  guard (Consensus.check t.cat t.jobs s.pool q e)
  return ⟨match e with
    | .send j _ => s.todo.erase j
    | .finish .. => s.todo,q⟩

def complete (t : Team) (s : State) :=
  s.todo.isEmpty && s.pool.active.isEmpty &&
    decide ((s.pool.slots.map Prod.fst).Perm (List.range t.count))

def visit (t : Team) : Nat → State → Bool
  | 0,_ => false
  | n+1,s =>
    match options s with
    | [] => complete t s
    | e::es => (e::es).all fun a => (step t s a).any (visit t n)

def check (t : Team) (h : Heap) := visit t (2*t.count+1) (start t h)

variable {t : Team} {s q : State} {n : Nat} {h : Heap} {e : Pool.Event}

theorem send {i} (hit : i ∈ s.todo) :
    Pool.Event.send i .remote ∈ options s ∧ Pool.Event.send i .inlineHere ∈ options s :=
  ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hit,by simp⟩),
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,hit,by simp⟩)⟩

theorem join {a} (hit : a ∈ s.pool.active) :
    Pool.Event.finish a.job (fun _ => 0) ∈ options s :=
  List.mem_append_right _ (List.mem_map.mpr ⟨a,hit,rfl⟩)

theorem covers (ok : visit t n s) (pick : e ∈ options s) :
    ∃ next, step t s e = some next ∧ visit t (n-1) next := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [visit] at ok
    cases found : options s with
    | nil => rw [found] at pick; contradiction
    | cons a more =>
      rw [found] at ok pick
      have yes := List.all_eq_true.mp ok e pick
      cases run : step t s e with
      | none => rw [run] at yes; contradiction
      | some next => rw [run] at yes; exact ⟨_,rfl,yes⟩

inductive Prefix (t : Team) (h : Heap) : State → Prop where
  | first : Prefix t h (start t h)
  | next {s : State} {e : Pool.Event} {q : State} : Prefix t h s → e ∈ options s → step t s e = some q → Prefix t h q

theorem agreement (hit : step t s e = some q) :
    Consensus.check t.cat t.jobs s.pool q.pool e := by
  simp only [step,bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,_,_,ok,eq⟩ := hit
  cases eq
  simpa [guard] using ok

theorem reached (ok : check t h) (ran : Prefix t h s) :
    Pool.Good t.cat h s.pool ∧ ∃ fuel, visit t fuel s := by
  induction ran with
  | first => exact ⟨⟨by simp [start,Work.independent],.start⟩,_,ok⟩
  | @next a b c _ pick hit ih =>
    obtain ⟨prior,fuel,pass⟩ := ih
    obtain ⟨_,found,left⟩ := covers pass pick
    cases found.symm.trans hit
    simp only [step,bind,Option.bind_eq_some_iff] at hit
    obtain ⟨pool,move,_,_,eq⟩ := hit
    cases eq
    exact ⟨Pool.next prior move,_,left⟩

theorem prefixSafe (fresh : Fresh h) (ok : check t h) (ran : Prefix t h s) :
    Work.independent s.pool.active ∧ Batch.valid s.pool.heap s.pool.slots ∧
      ∀ a ∈ options s, ∃ after, step t s a = some after := by
  obtain ⟨good,_,checked⟩ := reached ok ran
  refine ⟨good.1,Batch.accumulated fresh good.2,?_⟩
  intro a pick
  obtain ⟨_,hit,_⟩ := covers checked pick
  exact ⟨_,hit⟩

theorem finished (fresh : Fresh h) (ok : check t h) (ran : Prefix t h s)
    (stop : options s = []) :
    s.todo = [] ∧ s.pool.active = [] ∧
    (s.pool.slots.map Prod.fst).Perm (List.range t.count) ∧
    ∀ ws : List Window, ws.Perm (Batch.owned s.pool.slots) →
      (Rows.ids ws).Nodup ∧ ∀ a ∈ ws, (Rows.ids ws).count (origin a.base) = 1 ∧
        ¬live (Rows.close s.pool.heap ws).shared a.base := by
  obtain ⟨_,n,yes⟩ := reached ok ran
  cases n with
  | zero => contradiction
  | succ n =>
    simp [visit,stop,complete] at yes
    exact ⟨yes.1.1,yes.1.2,yes.2,fun _ perm =>
      Batch.drain (prefixSafe fresh ok ran).2.1 perm⟩

end Practical.CheckedFn.Teams

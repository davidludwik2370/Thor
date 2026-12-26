import P3WorkerLoans

/- An action accesses only an integer in its own slice, or every integer
   in order. Structural checking precedes any scheduling decision. -/
namespace Production.Standard.Workers
open PartC
set_option autoImplicit false

inductive Action where
  | inspect | increment
  deriving DecidableEq

structure Callback where
  entry : Site
  element : Site
  effect : Action
  deriving DecidableEq

inductive Call where
  | read | write | spawn | range (slice : Span) | split (cut : Nat) | partition (parts : Nat)
  deriving DecidableEq

def Call.mode : Call → Mode
  | .read => .read
  | .spawn => .move
  | .range r => .part r
  | _ => .write

inductive Op where
  | submit (p : Site) (name : Nat) (how : Call) (cb : Callback)
  | finish (p : Site) (name : Nat) (take : Bool)
  | print (p : Site) (i : Nat)
  | free (p : Site)
  deriving DecidableEq

structure Program where
  size : Nat
  origin : Site
  ops : List Op
  deriving DecidableEq

-- A single backing store in this executable fragment. Track every job,
-- including simultaneous readers and a set of disjoint writers. This pass
-- concerns *static* access. The runtime still has to test the endpoints.
inductive Own where
  | held | lent (js : Active) | sent (job : Nat) | gone
  deriving DecidableEq

def Own.outstanding : Own → Active
  | .lent js => js
  | .sent k => [⟨k,0,.move⟩]
  | _ => []

def Own.submit (s : Own) (key : Nat) (how : Call) (fn : Action) : Option Own := do
  guard (s != .gone && (how != .read || fn == .inspect))
  let t := Task.mk key 0 how.mode
  let after ← reserve s.outstanding t .remote
  match how with
  | .spawn => return .sent key
  | .partition _ => return .held
  | _ => return .lent after

def Own.finish (s : Own) (key : Nat) (take : Bool) : Option Own := do
  let pending ← complete s.outstanding key take
  return if pending.isEmpty then .held else .lent pending

def Own.step (s : Own) : Op → Option Own
  | .submit _ k c f => s.submit k c f.effect
  | .finish _ k take => s.finish k take
  | .print .. => if s != .gone && parent s.outstanding 0 false then some s else none
  | .free _ => if s == .held then some .gone else none

def checked (p : Program) : Bool :=
  0 < p.size && p.size * 8 < 2^63 && p.ops.foldlM Own.step Own.held == some Own.gone

theorem matchingOwner {job key take after}
    (joined : Own.finish (.sent job) key take = some after) :
    job = key ∧ take = true ∧ after = .held := by
  by_cases h : job = key <;> cases take <;>
    simp [Own.finish,Own.outstanding,complete,guard,h,Option.bind_eq_some_iff] at joined
  exact ⟨h,rfl,joined.symm⟩

theorem onlyOwner {s p next} (ok : Own.step s (.free p) = some next) :
    s = .held ∧ next = .gone := by
  cases s <;> simp [Own.step] at ok
  exact ⟨rfl,ok.symm⟩

-- A worker started by a successful call remains reserved even if the
-- machine did the work synchronously because it could not start a thread.
theorem blocksRelease {q key how cb after}
    (added : Own.submit (.lent q) key how cb = some after)
    (borrowed : how ≠ .spawn) (manual : ∀ n, how ≠ .partition n) (p) :
    Own.step after (.free p) = none := by
  simp only [Own.submit,bind,Option.bind_eq_some_iff] at added
  obtain ⟨_,_,jobs,_,result⟩ := added
  cases how <;> try contradiction
  all_goals cases result <;> rfl

end Production.Standard.Workers

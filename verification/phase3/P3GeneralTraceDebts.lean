import P3GeneralTraceWalk

namespace Production.Standard.General.History.SourcePlace.Calls.Replay
open PartC Control Lifetime
set_option autoImplicit false

-- Logical charges are read at the instant of binding. Aliases can
-- add more than one name for one identity. Releasing it retires all
-- matching charges. A handoff changes authority, never liveness.
def account (entry : Heap) (r : Row) (xs : Safety.BindingEvent)
    (before : Pure.Ledger) : Option Pure.Ledger := do
  guard (xs.all (Origins.permittedName entry r))
  let updated ← Origins.update before r
  return xs.foldl (fun s (name,w) => Pure.step s (.bind name w)) updated

theorem recorded {entry r names before after}
    (done : account entry r names before = some after) :
    Pure.changes entry r names before after := by
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨next,action,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases rest
  have paid : names.all (Origins.permittedName entry r) := by simpa [guard,failure] using ok
  refine ⟨fun b mem => Origins.presentName (List.all_eq_true.mp paid b mem),next,?_,rfl⟩
  unfold Origins.update at action
  split at action
  · cases action; simp_all
  · obtain ⟨w,found,action⟩ := Option.bind_eq_some_iff.mp action
    cases action
    have fact := (Origins.issuedOwner found).2
    simp_all
    exact ⟨w,fact.1,fact.2,rfl⟩
  · split <;> simp_all

def ledger (entry : Heap) : Pure.Ledger → Safety.Trace → Option Pure.Ledger
  | before,[] => some before
  | before,(r,names)::rest => do ledger entry (← account entry r names before) rest

theorem tracked {entry xs before after} (paid : ledger entry before xs = some after) :
    Pure.Tracked entry before xs after := by
  induction xs generalizing before with
  | nil =>
    cases paid
    exact .done _
  | cons pair xs ih =>
    obtain ⟨r,names⟩ := pair
    obtain ⟨next,change,tail⟩ := Option.bind_eq_some_iff.mp paid
    exact .more (recorded change) (ih tail)

structure Receipt where
  events : Safety.Trace
  answer : Flow.Answer

def history (pkg : Package) (fuel : Nat) : Option Receipt := do
  let (zs,a) ← walk (project pkg) fuel (beginAt pkg)
  guard (a.result = .returned [])
  let events := zs.map (event (project pkg))
  let [] ← ledger (beginAt pkg).1 [] events | none
  return ⟨events,a⟩

variable {pkg fuel receipt}

theorem historyOf (ran : history pkg fuel = some receipt) :
    ∃ zs last, walk (project pkg) fuel (beginAt pkg) = some (zs,receipt.answer) ∧
      receipt.events = zs.map (event (project pkg)) ∧
      receipt.answer.result = .returned [] ∧
      Flow.finish (m := (project pkg).machine) fuel (beginAt pkg) = some receipt.answer ∧
      Safety.Recorded (labels (project pkg)) (beginAt pkg) receipt.events last ∧
      authorized (receipt.events.map Prod.fst) ∧
      Pure.Tracked (beginAt pkg).1 [] receipt.events [] := by
  obtain ⟨⟨zs,a⟩,found,rest⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,ok,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨final,paid,rest⟩ := Option.bind_eq_some_iff.mp rest
  cases final with
  | cons => contradiction
  | nil =>
    cases rest
    obtain ⟨trace,last,steps,_⟩ := walked found
    obtain ⟨exactRun,current,_⟩ := Recorded.exactTrace trace
    refine ⟨zs,last,found,rfl,by simpa [guard,failure] using ok,
      exactRun,extracted steps,?_,tracked paid⟩
    simpa [List.map_map,Function.comp_def] using current

theorem settled (ran : history pkg fuel = some receipt) {i r names tail name w}
    (atStep : receipt.events.drop i = (r,names)::tail) (bind : (name,w) ∈ names) :
    Pure.Settlement.Fate (fun _ => False) (Production.origin w.base) (tail.map Prod.fst) := by
  obtain ⟨_,_,_,_,_,_,_,_,trace⟩ := historyOf ran
  exact Pure.Settlement.named trace (by simp) atStep bind

end Production.Standard.General.History.SourcePlace.Calls.Replay

import MsStack

namespace Practical.Memory.Debt
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Publication Practical.Calls Practical.CheckedFn
open Practical.Memory.Stack Pure.Settlement
set_option autoImplicit false

-- An activation's log contains its own instructions in lexical execution
-- order. Its children's private work is accounted for at their own entry.
-- Every named imported reference creates a new obligation in this log.
def reaches (out : Proposal) (r : Ref) :=
  ∃ l ∈ out.links, origin l.sent.original.base = r ∧
    At out.caller out.results l.path l.sent.published.base

structure Settled (ds : Pure.Ledger) (xs : Safety.Trace) (out : Proposal) : Prop where
  existing : ∀ d ∈ ds, Fate (reaches out) d.generation (xs.map Prod.fst)
  named : ∀ n r names tail site w, xs.drop n = (r,names)::tail → (site,w) ∈ names →
    Fate (reaches out) (origin w.base) (tail.map Prod.fst)

variable {before after : Pure.Ledger} {xs ys : Safety.Trace} {h : Heap} {out : Proposal}

theorem prepend (run : Pure.Tracked h before xs after) (suffix : Settled after ys out) :
    Settled before (xs ++ ys) out := by
  induction run with
  | done => exact suffix
  | more change _ ih =>
    have later := ih suffix
    constructor
    · exact fun _ d => Pure.Settlement.follows change d later.existing
    · intro n row names tail site w position found
      cases n with
      | zero =>
        simp only [List.drop_zero,List.cons_append,List.cons.injEq,Prod.mk.injEq] at position
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := position
        exact later.existing _ (Pure.Settlement.newName change found)
      | succ n => exact later.named n _ _ _ _ _ (by simpa using position) found

variable {s : Stack.Source} {c : Certificate} {f : Frame} {a : Call}
    {q : Point} {x : Activation.Input} {k : Callee} {result : Proposal}

theorem complete (closed : Closed s c) (ran : Returns s f xs out) (inside : c.region f) :
    Settled f.debt xs out := by
  induction ran with
  | @leave f b xs q vs out ran stop emitted =>
    obtain ⟨charged,yes⟩ := accountWith (reviewed closed inside ran.chosen) ran
    simp only [finishCheck,stop,emitted,Option.any_some,Bool.and_eq_true] at yes
    have settled : Settled (balance f xs) [] out := by
      refine ⟨?_,by simp⟩
      intro d mem
      obtain ⟨l,link,same⟩ := (ready yes.1).paid.named _ mem
      obtain ⟨delivered,original,rfl⟩ := List.mem_map.mp link
      obtain ⟨p,found,rfl⟩ := List.mem_map.mp original
      exact .result ⟨p,found,same,(ready yes.1).dst p found⟩
    simpa using prepend (tracked charged) settled
  | invoke pause nested _ _ last =>
    obtain ⟨_,good,_,ran⟩ := child closed inside pause
    have answer := (summary closed nested good).1
    have tail := last (closed.resume _ inside _ _ _ _ _ pause _ answer).2
    exact prepend ran ⟨fun _ mem => tail.existing _ (Install.prior mem),tail.named⟩

-- On resumption, every named returned owner, including nested rows,
-- is new to the calling context and is tracked to release or publication.
theorem imported (closed : Closed s c) (inside : c.region f)
    (pause : Pause s f a q xs x k) {calls} (nested : Returns s (entry k x) calls result)
    (rest : Returns s (back f a q (balance f xs) result) ys out)
    {p r} (visible : At result.caller result.results p r) (bound : Install.namedAt (a.dest p)) :
    (∃ w, w.base = r ∧ x.heap.next ≤ w.base.generation ∧ Authority.CanEnd result.caller w) ∧
    Fate (reaches out) (origin r) (ys.map Prod.fst) := by
  obtain ⟨reply,_,_,_,issued⟩ := summary closed nested (child closed inside pause).2.1
  have tail := complete closed rest (closed.resume _ inside _ _ _ _ _ pause _ reply).2
  obtain ⟨d,has,same,_⟩ := Install.namedChild (k := caller f a q (balance f xs)) issued visible bound
  exact ⟨releasable issued visible,same ▸ tail.existing d has⟩

theorem exit (closed : Closed s c) (ran : Returns s f xs out) (inside : c.region f) :
    Functions.ReturnFrame f.arg.heap (deliver out) ∧
    Settled f.debt xs out ∧
    ∀ r : Ref, f.arg.heap.next ≤ r.generation →
      (r ∈ out.caller.shared.objects.map Prod.fst ∨ r ∈ out.caller.shared.owners.map Prod.fst) →
      ∃ p, At out.caller out.results p r := by
  obtain ⟨_,_,_,_,ok⟩ := summary closed ran inside
  exact ⟨(ready ok).restored,complete closed ran inside,fun _ n m => survivor ok n m⟩

end Practical.Memory.Debt

import P3FlowChecks
import P3MapMachine

/- Finite paths through a nondeterministic machine. A schedule is
   evidence for one permitted outcome. It is never a safety premise. -/
namespace Production.Standard.Flow
open PartC Vetting
set_option autoImplicit false

variable {m : Machine} (choose : m.Control → Nat)

def play : Nat → Config m → Option Answer
  | 0,_ => none
  | n+1,q =>
    match perform m q.1 (m.next q.2 (choose q.2)) with
    | .inl result => some ⟨[],result,q.1.shared⟩
    | .inr e =>
      if passes q.1 e.access then (play n e.after).map fun a =>
        {a with output := e.out.toList ++ a.output}
      else none

theorem played {n q a} (hit : play (m := m) choose n q = some a) :
    Observed (motion m) q (.finite a.output a.result a.shared) := by
  induction n generalizing q a with
  | zero => contradiction
  | succ n ih =>
    rw [play] at hit
    split at hit
    · rename_i eq
      cases hit
      exact ⟨_,.nil _,rfl,choose q.2,eq⟩
    · rename_i e eq
      split at hit
      · rename_i ok
        obtain ⟨answer,rest,rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨r,path,done⟩ := ih rest
        refine ⟨r,Steps.cons (r := e.after) (out := e.out) ?_ path,done⟩
        exact ⟨e,⟨choose q.2,eq⟩,fun a act _ => passesIff.mp ok a act,rfl,rfl⟩
      · contradiction

end Production.Standard.Flow

namespace Production.Standard.Calls.Mapping
open PartC
set_option autoImplicit false

-- Use the launch code only at a fork. The parent can separately
-- exercise output refusal without making thread creation fail.
def policy (localFirst : Bool) (launchCode : Nat) (refuse := false) : Mode → Nat
  | .parent s =>
    match s.frame.scopes with
    | ⟨.scan _ _ (.fork _)::_,_⟩::_ => launchCode
    | _ => if refuse then 1 else 0
  | .busy _ t => if localFirst && !t.caller.isEmpty then t.remote.length else 0

end Production.Standard.Calls.Mapping

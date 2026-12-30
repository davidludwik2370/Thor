import MsMethods
import MsFragmentChecks
import MsDepthChecks
import VtMethodChecks
import VtCallChecks

namespace Practical.Memory.MethodChecks
open PartC Production Production.Standard Flow Vetting
open Practical.Verdicts Cases Practical.Cleanup.Program
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def simple : Alternative.Review (Cases.machine {}) := ⟨search {},.absent⟩
def sample := {simple with primary := {simple.primary with domain := none, samples := [main]}}
def unknown : Alternative.Review (Cases.machine {extra := .gap}) :=
  ⟨search {extra := .gap}, .absent⟩
-- domain
#guard Methods.route CallChecks.route == some .composed &&
  Methods.route simple == some .paths && (Methods.route sample).isNone &&
  (Methods.route unknown).isNone

-- completeAlternatives
#guard Verdicts.MethodChecks.methods.all fun k =>
  Methods.route (Verdicts.MethodChecks.proof {} k) == some (.structural k) &&
  (Methods.route (Verdicts.MethodChecks.proof {extra := .gap} k)).isNone &&
  (Methods.route (Verdicts.MethodChecks.proof {one := .freed} k)).isNone &&
  (Methods.route (Verdicts.MethodChecks.proof {zero := .nilCall} k)).isNone &&
  states.all fun q => (Methods.route (m := Cases.machine {})
    ⟨search {} 1,.table (table {} k (states.erase q))⟩).isNone

def repeated := table {extra := .diverge} .statement (states ++ [(empty,.loop)])

theorem repeatable :
    (∃ p : Cut.Proof (Cases.machine {extra := .diverge}),
      Safe (memory (Cases.machine {extra := .diverge})) ∧
      ∀ q, Flow.Entry (Cases.machine {extra := .diverge}) q → Cut.covered p q) ∧
      Verdicts.Table.work repeated ≤ 4096 :=
  Methods.arms (t := repeated) (by decide +kernel)

-- Bind a real return to the continuation of a procedure. The proof
-- still requires the caller to check every later read and release.
open Practical.Memory.StackChecks
theorem recursiveOwner (path : List Nat) (valid : ∀ j ∈ path, j = 1 ∨ j = 2) :
    (∃ xs, Stack.Returns program (initial 1) xs reply) ∧
    Fragment.scan (fun _ => false) 30
      (beginAt reply.caller (resumed 1).store
        (Practical.Cleanup.Cases.seq [Practical.Cleanup.Cases.touch Practical.Cleanup.Cases.first,
          Practical.Cleanup.Cases.free Practical.Cleanup.Cases.first])) :=
  ⟨DepthChecks.terminates (DepthChecks.anyDepth path valid 1),by decide +kernel⟩

-- staleResult
#guard !Fragment.scan (fun _ => false) 30
    (beginAt reply.caller (resumed 1).store
      (Practical.Cleanup.Cases.seq [Practical.Cleanup.Cases.free Practical.Cleanup.Cases.first,
        Practical.Cleanup.Cases.touch Practical.Cleanup.Cases.first]))

end Practical.Memory.MethodChecks

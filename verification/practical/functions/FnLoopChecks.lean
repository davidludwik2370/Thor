import FnProofChecks

namespace Practical.CheckedFn.LoopChecks
open PartC Production Production.Standard Production.Standard.General
open Flow History Safety Practical.Cleanup Program Practical.Calls Example ProofChecks
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

-- Either stay in a loop forever, trap, or return. If the second
-- state tries to touch one byte beyond the view, the first visit
-- already suffices to refute every possible certificate.
def cycle (bad : Bool) : Machine where
  Control := Bool
  pointerBytes := 8
  positive := by decide
  start := fun _ => none
  next s i := if i == 0 then
      .load (source Cases.first) held.window (if s && bad then 8 else 0) 1 "bytes" (fun _ => !s)
    else if s then .stop (.trapped defaultSite "halt") else .stop (.returned [])

def review (bad : Bool) : Kernel.Rules (cycle bad) where
  p := {
    labels := ⟨fun _ _ => [path Cases.first held],fun _ _ => []⟩
    fork := fun _ => true
    covers := by
      intro _ i
      cases i with
      | zero => exact .inl rfl
      | succ => exact .inr ⟨rfl,rfl⟩
    output := fun q _ => some ⟨[],q.1,[]⟩ }

def state (bad b : Bool) : Config (cycle bad) := (args.heap,b)
def compareRows (x y : (Heap × Bool) × Pure.Ledger) := decide (x = y)

def keyFor (bad : Bool) : Cycles.Key (cycle bad) where
  same a b := compareRows a b
  faithful := by intro a b; simp only [compareRows,decide_eq_true_eq]; exact Iff.rfl

def rows (bad : Bool) : List (Cycles.RowAt (cycle bad)) :=
  [(state bad false,[]),(state bad true,[])]

theorem allVisits : Kernel.accepts (review false) (state false false) :=
  Cycles.closed (key := keyFor false) (rows := rows false) (fuel := 0) (by decide +kernel)

-- truncated
#guard !(Kernel.finite (review false) (state false false) 12) &&
  !(Cycles.table (keyFor false) (review false) (state false false) [(state false false,[])] 0) &&
  !(Cycles.table (keyFor false) (review false) (state false false)
    [(state false false,[]),(state false true,[⟨held.window.base,defaultSite⟩])] 0) &&
  !(Cycles.table (keyFor true) (review true) (state true false) (rows true) 0)

def readAt (s : Bool) : Move (cycle true) :=
  ⟨some (source Cases.first),some (.read held.window (if s then 8 else 0) 1),none,
    state true (!s)⟩

theorem cannotHide : ¬Kernel.accepts (review true) (state true false) := by
  intro assumeOK
  have reached : Kernel.Prefix (cycle true) (state true false) (state true true) :=
    .step (e := readAt false) .first ⟨0,rfl⟩
  have legal := (Kernel.attempt assumeOK reached (e := readAt true) ⟨0,rfl⟩).1
    (.read held.window 8 1) rfl
  have blocked : permitted args.heap (.read held.window 8 1) = false := by decide +kernel
  exact Bool.false_ne_true (blocked.symm.trans (permittedIff.mpr legal))

end Practical.CheckedFn.LoopChecks

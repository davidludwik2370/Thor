import MsUnwind
import MsRelocation

namespace Practical.Memory.Helpers
open PartC Production Production.Standard Flow Vetting
open Production.Standard.General hiding origin
open History Safety Practical.Cleanup Program
set_option autoImplicit false

open Order
def flush (s : Program.Store) (writes : List (Option Place × Handle)) :=
  writes.foldl (fun st x => Program.write st x.1 x.2) s

theorem arity (s : Program.Store) (ps : List (Option Place)) (vs : List Handle) :
    (if ps.length = vs.length then some (flush s (ps.zip vs)) else none) = placeAll s ps vs := by
  induction ps generalizing s vs with
  | nil => cases vs <;> rfl
  | cons p ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.length_cons,Nat.succ.injEq,List.zip_cons_cons,placeAll]
      exact ih _ _

-- Read all RHSs into a private array before the very first commit.
def parallel (s : Program.Store) (ps : List (Option Place)) (qs : List Place) := do
  let vs ← qs.mapM (fetch s)
  let batch := ps.zip vs
  let written ← (if ps.length = vs.length then some (flush s batch) else none)
  return (written,batch)

theorem simultaneous (s ps qs) : parallel s ps qs = assign s ps qs := by
  simp only [parallel,arity,assign]
  rfl

-- A named result records the places to load *after* the last helper.
-- An expression result stores the current values in private slots.
def stage (s : Program.Store) (xs : List Program.Operand) (namedResult : Bool) : Option Program.Store :=
  match xs.mapM (operand s.slots s.flags) with
  | none => none
  | some values =>
    if namedResult then some {s with publish := .final xs}
    else some {s with publish := .now values}

theorem staged (s xs mode) : stage s xs mode = Program.save s xs mode := by
  unfold stage Program.save
  cases xs.mapM (operand s.slots s.flags) <;> cases mode <;> rfl

def emit (s : Program.Store) (next : Cursor Action) : Action → Option (Instruction State)
  | .borrow d p i n => do
    let v ← fetch s p
    let sub ← Relocation.view v.window i n false
    return jumpTo next (put s d {v with window := sub})
  | .bind ps qs => do
    let (k,writes) ← parallel s ps qs
    return jumpTo next k (writes.flatMap named)
  | .output xs mode => do return jumpTo next (← stage s xs mode)
  | a => action s next a

theorem emitted (s next a) : emit s next a = action s next a := by
  cases a <;> first | rfl | simp [emit,action,Relocation.projection,simultaneous,staged]

def inst (s : State) (pick : Bool) : Option (Instruction State) :=
  let enter := Unwind.encode s.pc
  let op := Unwind.tick (capture s.data) (s.data.flags.lookup ·) pick enter
  match Unwind.project op with
  | .perform a next => emit s.data next a
  | .advance next => some (jumpTo next s.data)
  | .finish _ => do return .stop (.returned ((← results s.data).map value))
  | .invalid => none
  | .trap => some (.stop (.trapped defaultSite "trap"))

theorem steps (s pick) : inst s pick = Program.execute s pick := by
  simp only [inst,Unwind.lowered,emitted,Program.execute,Program.edge]
  cases Order.next (capture s.data) (fun i => s.data.flags.lookup i) pick s.pc <;> rfl

end Practical.Memory.Helpers

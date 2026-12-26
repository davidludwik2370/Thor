import P3NumberPlan
import P3MapMachine

namespace Production.Standard.Numbers
open PartC
set_option autoImplicit false

-- Check the access schedule before using it for a closed source
-- decision. Skipping an allocation or reading an old generation makes
-- this extension decline the program, never mark it safe or invalid.
structure Slots where
  next : Nat := 1
  active : List Binding := []
  deriving DecidableEq

def Slots.step (s : Slots) : Op → Option Slots
  | .acquire _ b =>
    if b.slot == s.next then some ⟨s.next+1,b::s.active⟩ else none
  | .read _ b => if s.active.contains b then some s else none
  | .release _ b =>
    if s.active.contains b then some {s with active := s.active.erase b} else none
  | .output .. => some s

def complete (ops : List Op) : Bool :=
  (ops.foldlM Slots.step {}).any (·.active.isEmpty)

-- A logical cell carries the canonical value. The native digit layout,
-- stack scratch space and reuse of unnamed intermediates are private.
-- Only materialized nonzero named owners need persistent storage here.
def stored (b : Binding) := b.number.asRat != 0

def contents (b : Binding) : PartC.Value :=
  ⟨b.number.kind.name,ThorFrontResolve.spelling b.number.display,[]⟩

structure State where
  todo : List Op
  live : List (Nat × Window) := []
  errorAt : Option Site := none

def tick (st : State) (choice : Nat) : Flow.Instruction State :=
  if let some p := st.errorAt then .stop (.trapped p "numeric storage mismatch") else
  match st.todo with
  | [] => .stop (.returned [])
  | op::rest =>
    let tail := {st with todo := rest}
    match op with
    | .output p text => .advance p (some (.io "stdout" (ThorFrontResolve.spelling text))) tail
    | .acquire p b =>
      if !stored b then .advance p none tail
      else if choice != 0 then .stop (.trapped p "allocation")
      else .allocate p b.slot 0 (contents b) fun w =>
        {tail with live := (b.slot,w)::tail.live}
    | .read p b =>
      if !stored b then .advance p none tail
      else match st.live.lookup b.slot with
        | none => .stop (.trapped p "missing owner")
        | some w => .load p w 0 w.size b.number.kind.name fun v =>
          if v.bits = (contents b).bits then tail
          else {tail with errorAt := some p}
    | .release p b =>
      if !stored b then .advance p none tail
      else match st.live.lookup b.slot with
        | none => .stop (.trapped p "missing owner")
        | some w => .release p w {tail with live := st.live.filter (·.1 != b.slot)}

def machine (ops : List Op) : Flow.Machine where
  Control := State
  pointerBytes := 8
  positive := by decide
  start
    | .start .. => some {todo := ops}
    | _ => none
  next := tick

def runtime (ops : List Op) : Flow.Runtime :=
  ⟨machine ops,⟨["main"],[],[("main","proc",[],[])],[]⟩,Calls.Mapping.forced (machine ops)⟩

def readSource (p : Platform) (i : Origins.Prepared) : Option Flow.Runtime := do
  match recognize p i with
  | some ops => if complete ops then some (runtime ops) else none
  | none => none

def extend (more : Flow.Source) : Flow.Source := fun p i =>
  match readSource p i with
  | some r => .accept r
  | none => more p i

end Production.Standard.Numbers

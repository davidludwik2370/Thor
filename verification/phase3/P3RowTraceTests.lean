import P3RowTrace
import P3RowCases

/- A caller harness for the helper read from row_contracts/main.thor.
   Only the helper comes from source. The two continuations are typed
   instructions, not claims about parsing an arbitrary main. -/
namespace Production.Standard.Packages.RowExample
open PartC Flow Contracts.Rows
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def traversalBody : Option (Contracts.Rows.Path × Site) := do
  let p ← atName "clear_rows"
  let [] ← Contracts.Rows.audit p | none
  let [d] := p.obligations | none
  let [x] ← exits p | none
  return (x,d.input.binder)

def clearing : Site := ("/p/main.thor",458,469)
def formal : Site := ("/p/main.thor",419,423)
def log : Contracts.Rows.Path := {log := [⟨clearing,formal,.rows⟩]}

theorem concrete : traversalBody = some (log,formal) := by decide +kernel

theorem location (table : Window) (rows : List Window) :
    (traversalBody.map fun (path,binder) => cleanupPlan path binder table rows) =
      some (rows.map (clearing,·)) := by
  rw [concrete]
  simp [log,cleanupPlan]

inductive PC where
  | begin
  | save (row : Window)
  | drain (outer row : Window) (todo : List (Site × Window))
  | finish
  | unresolved

def startRow : Site := ("caller.thor",1,2)
def startTable : Site := ("caller.thor",3,4)
def thenUse : Site := ("caller.thor",5,6)

def next (stale : Bool) : PC → Instruction PC
  | .begin => .allocate startRow 0 0 (Pilot.encode 17) .save
  | .save row =>
    match Calls.encode (.view row) with
    | none => .opaque startTable none .unresolved
    | some value =>
      .allocate startTable 1 0 value fun outer =>
        match traversalBody with
        | some (x,binder) => .drain outer row (cleanupPlan x binder outer [row])
        | none => .unresolved
  | .drain outer row ((site,owner)::rest) =>
    .release site owner (.drain outer row rest)
  | .drain outer row [] =>
    if stale then .load thenUse {row with owner := none} 0 8 "int" (fun _ => .finish)
    else .release thenUse outer .finish
  | .finish => .stop (.returned [])
  | .unresolved => .opaque thenUse none .unresolved

def model (stale : Bool) : Flow.Machine :=
  ⟨PC,8,by decide,fun _ => some .begin,fun s _ => next stale s⟩

def start (stale) : Config (model stale) := (⟨Literal.initial,1⟩,PC.begin)

theorem finalHeap : Flow.finish 5 (start false) = some ⟨[],.returned [],Literal.initial⟩ := by
  decide +kernel

theorem allowed : Vetting.Safe (memory (model false)) := by
  apply invariant (fun _ _ => rfl)
  · exact ⟨start false,[],[],Flow.emptyInput,rfl⟩
  · rintro q ⟨args,stdin,_,eq⟩
    have entry : enter (model false) (initial args stdin) = some (outside stdin (start false)) := rfl
    rw [entry] at eq
    cases eq
    exact ⟨5,_,by rw [changeInput,finalHeap]; rfl⟩

def trace := [startRow,startTable,clearing,thenUse]

theorem detected : Vetting.Failure (memory (model true)) trace :=
  failed (q := start true) (n := 4) (hist := [])
    (.start ⟨[],[],Flow.emptyInput,rfl⟩) (by decide +kernel)

theorem cannotCertify : ¬ Vetting.Safe (memory (model true)) :=
  fun safe => Vetting.incompatible safe detected

end Production.Standard.Packages.RowExample

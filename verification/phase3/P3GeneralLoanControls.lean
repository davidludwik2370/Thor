import P3GeneralLoanVisits
import P3GeneralTraceRoundTrip

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Loans.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
open Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 210000000

def firstFrame (fs : Files) : Option (Contracts.Summary × Agreement.Frame) := do
  let r ← examine fs
  let some x := r.frames[1]? | none
  return (← x.unit.summary,x.frame)

-- Alter the order in which the same three references are used.
-- Read twice through the loan, read the original after last use, and
-- read the owner in between. The last order violates exclusivity.
def orders : Option (List Bool) := do
  let (s,f) ← firstFrame ct_exclusive
  let [x] := f.inputs | none
  let [(_,y)] := f.outputs | none
  let [loanRead,ownerRead,cleanup] := f.later.filter (fun r => (accessed r.op).isSome) | none
  return [screen s f,competing x.path y true loanRead,competing x.path y true ownerRead,
    duration x.path y true [loanRead,loanRead,ownerRead,cleanup],
    duration x.path y true [ownerRead,loanRead,cleanup],
    duration x.path y true [loanRead,ownerRead,loanRead,cleanup],
    duration x.path y false [loanRead,ownerRead,loanRead,cleanup],
    duration x.path y false [cleanup,loanRead],duration x.path y false [loanRead,cleanup],
    screen s {f with later := [ownerRead,loanRead,cleanup]}]

theorem lastUse : orders = some [true,false,true,true,false,false,true,false,true,false] := by
  decide +kernel

-- Preserve the address and bytes, but remove the formal's origin or
-- substitute a different ticket. Checking just the extent accepts both.
def changedView : Option (List Bool) := do
  let (s,f) ← firstFrame ct_view
  let [(c,y)] := f.outputs | none
  let [x] := f.inputs | none
  let noPath := {y with localSlot := {y.localSlot with life := .local 975},lineage := []}
  let another := {y with epoch := some 975}
  let same := {x with path := {x.path with epoch := some 975}}
  return [screen s f,screen s {f with outputs := [(c,noPath)]},screen s {f with outputs := [(c,another)]},
    supports {f with inputs := [same]} y [x.component],supports f y [],
    screen s {f with outputs := []},screen s {f with outputs := [(c,y),(c,y)]},
    screen s {f with inputs := [x,x]},screen s {f with inputs := []},
    screen s {f with inputs := [{x with rows := [y]}]}]

theorem origins : changedView = some [true,false,false,false,false,false,false,false,false,false] := by
  decide +kernel

-- Two nonexclusive arguments may refer to the same allocation.
-- A write through the read-only parameter is a different obligation.
def changedInput : Option (List Bool) := do
  let (s,f) ← firstFrame ct_both
  let [src,dst] := f.inputs | none
  let [a,b] := s.demands | none
  let swapped := {src with path := dst.path}
  let exclusive := {b with clause := {b.clause with kind := .exclusive}}
  return [screen s f,screen s {f with inputs := [swapped,dst]},screen {s with demands := [a,exclusive]} f,
    screen {s with demands := [a]} f,
    screen s {f with inputs := [src,{dst with path :=
      {dst.path with allocation := {dst.path.allocation with mutable := false}}}]},
    screen s {f with after := {f.after with shared := {f.after.shared with objects := []}}}]

theorem aliases : changedInput = some [true,false,false,false,false,false] := by
  decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Loans.Tests

import P3GeneralTraceRoundTrip

namespace Production.Standard.General.History.SourcePlace.Calls.Replay.Tests
open PartC Control Lifetime Packages.Replay General.Reference.Surface.Tests
set_option autoImplicit false

open RequestTests (host)
open General.Reference.ClosedTests (api requested)
set_option maxRecDepth 120000
set_option maxHeartbeats 190000000

def accesses (fs : Files) : Option (List Row) := do
  let r ← examine fs
  return r.receipt.events.map Prod.fst |>.filter fun (e : Row) => !e.routes.isEmpty

def rooted (fs : Files) := do
  let rows ← accesses fs
  return (rows.flatMap Row.routes).map fun (a : AccessPath) =>
    (a.path.length,a.allocation.base.offset,a.lineage.length)

-- The store through a returned view in another procedure and the
-- subsequent read use the same offset, through distinct source names.
theorem branchesOfAlias :
    rooted ct_alias = some [(2,8,7),(1,8,2),(0,0,1)] := by decide +kernel

def epochs := do
  let rows ← accesses ct_moved
  return (rows.flatMap Row.routes).map fun (a : AccessPath) => (a.epoch,a.allocation.owner)

theorem beforeAfter :
    epochs = some [(some 0,none),(some 0,some 0),(some 1,none),(some 1,some 1)] := by
  decide +kernel

def distinguish := do
  let r ← examine ct_two
  let [root,a,b] := r.frames | none
  return (a.site.declaration == b.site.declaration,a.site.id.serial != b.site.id.serial,
    [root,a,b].map fun (s : Sample) => s.frame.flag.map Agreement.Outcome.value)

theorem visits :
    distinguish = some (true,true,[none,some false,some true]) := by decide +kernel

def outstanding (fs : Files) := do
  let r ← examine fs
  let noDrops := r.receipt.events.filter fun (x : Row × Safety.BindingEvent) => match x.1.op with
    | some (.release _) => false
    | _ => true
  let debts ← ledger (Authority.enter Literal.initial []) [] noDrops
  return !debts.isEmpty

theorem missingCleanup :
    outstanding ct_moved = some true ∧ outstanding ct_deferred = some true ∧
    outstanding ct_owned = some true ∧ outstanding ct_unused = some false := by decide +kernel

def substitutedTicket := do
  let [_,_,reader,_] ← accesses ct_moved | none
  let [a] := reader.routes | none
  return (Recorded.identified reader,Recorded.identified {reader with routes := []},
    Recorded.identified {reader with routes := [{a with epoch := some 0}]},
    Recorded.identified {reader with routes := [a,a]})

theorem previousAuthority :
    substitutedTicket = some (true,false,false,false) := by decide +kernel

def missing := do
  let pkg ← fromSource host (input ct_alias .build)
  return ((review pkg 0).isSome,(review {pkg with units := []} 1600).isSome,
    (review {pkg with units := pkg.units ++ pkg.units} 1600).isSome)

theorem incomplete :
    missing = some (false,false,false) ∧
    accepts [.native "int"] [.flag true] = false ∧
    accepts [.native "int"] [.int 1,.int 2] = false ∧
    accepts [.native "int"] [] = false ∧
    accepts [.native "bool",.native "int"] [.flag false,.int 2] = true := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.Replay.Tests

import FnSiteChecks
import FnLoopChecks
import FnTeamChecks
import FnLaunch

namespace Practical.CheckedFn.Grid
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Order Program Cases Practical.Calls Example
set_option autoImplicit false

def bit (i k : Nat) := i.testBit k

def overrideAt (i : Nat) : ThorChecks.Override :=
  {bounds := [none,some false,some true][i%3]?.join}

def access (profile shape : Nat) (i : Int) : String :=
  let mode : Profile.Mode := ⟨fun _ => some (if bit profile 0 then .migrated else .thor),
    bit profile 1,!bit profile 2,!bit profile 3⟩
  let site : Emission.AtSite :=
    ⟨defaultSite,overrideAt (shape/9),overrideAt (shape/3),overrideAt shape⟩
  let xs := PolicyChecks.header
  if !Emission.staticCheck mode site [(xs,i)] then "excluded" else
  match PolicyChecks.outcome mode defaultSite xs i with
  | none => "refused"
  | some none => "trap"
  | some (some off) => "at" ++ toString off

-- Vary both sides of the call and its selected runtime choices.
def nested (i : Nat) :=
  let lose := bit i 0
  let single := bit i 1
  let kill := bit i 2
  let sent := bit i 3
  let settle := bit i 4
  let trap := bit i 5
  let wrongly := bit i 6
  let delay := bit i 7
  let stop := bit i 8
  let drop := if delay then later else free
  let back := seq [if sent then drop dest else .skip,if settle then free second else .skip,
    if wrongly then touch dest else .skip, if trap then .trap else .skip]
  let pri := if kill then seq [one second,bind (.temp 7) second,free second]
    else seq [one second,bind (.temp 7) second]
  let g := JoinChecks.script (.choose pri .trap) back
  Splice.check {g with
    cat := if lose then catalog [node 1] else both
    use := if single then {use with expr := .literal (some (key 1))} else use
    site := {g.site with inputs := [.temp 7],fuel := if stop then 0 else 48}} args

-- A read may be retained via a second alias, even when the root
-- variable changes. Pending cleanup is only drained on normal exit.
def exits (i : Nat) :=
  let m := {ProofChecks.policy with assertions := bit i 0}
  let action := if bit i 1 then free first else Code.skip
  let cleanup := if bit i 2 then later first else Code.skip
  let read := if bit i 3 then touch second else Code.skip
  let expr := if bit i 4 then Guards.assertion m (seq [read,.action (.mark 0 true)]) 0 else read
  let ending := if bit i 5 then Code.trap else if bit i 6 then publish [second] else Code.skip
  let other := if bit i 7 then touch second else free first
  Policy.test m empty {} false 64 (seq [one first,bind second first,
    .choose other (seq [cleanup,action,expr,ending])])

def dimensions (limit : Nat) (count : Int) (width : Nat) (service : Bool) :=
  match Profile.reserve limit count width service with
  | .stop => "stop"
  | .allocate n => toString n

def lines : IO Unit := do
  for p in [:16] do
    for a in [:27] do
      for i in [-5,-4,-1,0,3,4] do
        IO.println s!"index {p} {a} {i} {access p a i}"
  for i in [:512] do
    IO.println s!"nested {i} {nested i}"
  for i in [:256] do
    IO.println s!"exit {i} {exits i}"
  for limit in [0,8,2^31-1,2^63-1] do
    for count in [-2,-1,0,1,2,7,8,9,2^31-1,2^31,2^63-1,2^63] do
      for width in [0,1,2,8,2^32] do
        for service in [false,true] do
          IO.println s!"size {limit} {count} {width} {service} {dimensions limit count width service}"

end Practical.CheckedFn.Grid

#eval Practical.CheckedFn.Grid.lines

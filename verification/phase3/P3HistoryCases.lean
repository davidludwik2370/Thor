import P3StationCases
import P3StationReplay

namespace Production.Standard.Provision.Process.Driver.Tests.History
open PartC Native
open ThorShipCall (Call)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def old : Tree := [("/p/src/m.odin",[64])]
def modified := Delivery.serialCall cmd

def attempts : Service := fun exe _ i cwd c fs =>
  if exe != [7,8] || cwd != "/p" then none
  else match i with
    | 0 => if c == cmd && fs == old then some {ok with status := .exit 1, stderr := [128]} else none
    | 1 => if c == cmd && fs == bytes then some {ok with status := .unixSegmentation} else none
    | 2 => if c == modified && fs == bytes then some ok else none
    | _ => none

-- Fail on the original bytes, replace them, see a silent fault and
-- retry serially. Mutations change just one event at a time.
def script (replacement : Option Tree) (third : Call) : Nat → Command Nat Unit
  | 0 => .step (.advance (some (.select old [] [])) 1)
  | 1 => .invoke cmd (fun r => if r.map (·.stderr) == some [128] then 2 else 99)
  | 2 => .step (.advance (some .abandon) 3)
  | 3 => .step (.advance (replacement.map fun tree => .select tree [] []) 4)
  | 4 => .invoke cmd (fun r => if r.map (·.status) == some .unixSegmentation then 5 else 99)
  | 5 => .invoke third (fun r => if r.map (·.status) == some (.exit 0) then 6 else 99)
  | 6 => .step (.exit 0 none)
  | _ => .step (.fault "unexpected compiler response")

def runSteps (code : Nat → Command Nat Unit) :
    Nat → Mode Nat → Native.Record → Option (List Delivery.Invocation × Option Binary)
  | 0,_,_ => none
  | fuel+1,q,r =>
    match drive attempts code q with
    | .advance ev next => runSteps code fuel next (Native.observe r (ev.map Action.event))
    | .exit 0 _ => some (r.launches,r.product)
    | _ => none

def replayed (files : Option Tree) (last : Call := modified) :=
  runSteps (script files last) 10 (.user ⟨platform,"/p",0,none⟩ 0) {}

theorem repaired : replayed (some bytes) =
    some ([(cmd,old),(cmd,bytes),(modified,bytes)],some executable) := rfl
example : replayed none = none := by decide +kernel
example : replayed (some old) = none := by decide +kernel
example : replayed (some bytes) cmd = none := by decide +kernel
example : replayed (some bytes) (modified.1,modified.2.1,[("mode","changed")]) = none :=
  by decide +kernel
example : replayed (some (bytes ++ [("extra",[8])])) = none := by decide +kernel

-- No image even if the failing compiler left valid bytes at the output.
example : linkEvent cmd (attempts [7,8] platform 0 "/p" cmd old) = none := rfl
example : linkEvent cmd (attempts [7,8] platform 1 "/p" cmd bytes) = none := rfl
example : linkEvent modified (attempts [7,8] platform 2 "/p" modified bytes) =
    some (.linked executable) := rfl

end Production.Standard.Provision.Process.Driver.Tests.History

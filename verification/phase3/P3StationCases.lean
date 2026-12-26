import P3StationProofs
import P3Requests

namespace Production.Standard.Provision.Process.Driver.Tests
open PartC Native
open ThorShipCall (Call)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def cmd : Call := ("/env/odin",["build","/p/src"],[])
def bytes : Tree := [("/p/src/m.odin",[65])]
def platform : Platform := {RequestTests.host with tools := [("/env/odin",[7,8])]}
def ctx : Context := ⟨platform,"/p",2,some bytes⟩
def ok : Return := {status := .exit 0, output := some ⟨"/p/out",⟨1,[3]⟩⟩}
def executable : Binary := ⟨"/p/out",[1,3]⟩
def service : Service := fun exe p i cwd c fs =>
  if exe == [7,8] && p.host == platform.host && i == 2 && cwd == "/p" && c == cmd &&
      fs == bytes then some ok else none

def ask : Unit → Command Unit Unit := fun _ => .invoke cmd (fun _ => ())
def observe (ctx : Context) (s : Service := service) : Option (Option Binary × Nat) :=
  match drive s ask (.user ctx ()) with
  | .advance (some (.invoke _)) next =>
    match drive s ask next with
    | .advance (some (.linked b)) (.user later _) => some (some b,later.index)
    | .advance none (.user later _) => some (none,later.index)
    | _ => none
  | _ => none

theorem received : observe ctx = some (some executable,3) := by decide +kernel
example : observe {ctx with selected := none} = none := by decide +kernel
example : observe {ctx with selected := some []} = some (none,3) := by decide +kernel
example : observe {ctx with cwd := "/other"} = some (none,3) := by decide +kernel
example : observe ctx.after = some (none,4) := by decide +kernel
example : observe {ctx with platform := {platform with tools := []}} =
    some (none,3) := by decide +kernel
example : observe {ctx with platform := {platform with tools := platform.tools ++ platform.tools}} =
    some (none,3) := by decide +kernel
example : observe {ctx with platform := {platform with tools := [("/env/odin",[7,9])]}} =
    some (none,3) := by decide +kernel

def stale : List Return :=
  [{ok with status := .exit 1}, {ok with status := .unixSegmentation},
   {ok with status := .abnormal}, {ok with timedOut := true}, {ok with oversized := true},
   {ok with output := none}, {ok with output := some ⟨"",⟨1,[3]⟩⟩}]

theorem refused : stale.map (fun reply => observe ctx (fun _ _ _ _ _ _ => some reply)) =
    List.replicate 7 (some (none,3)) := by decide +kernel
example : (["check","run","test","vet",""].map fun verb =>
    ok.product (cmd.1,[verb],[])) = List.replicate 5 none := by decide +kernel

def blocked (a : Action) : Bool :=
  match carry (S := Unit) (W := Unit) ctx (.advance (some a) ()) with
  | .fault _ => true
  | _ => false

example : blocked (.invoke cmd) = true := by decide +kernel
example : blocked (.linked executable) = true := by decide +kernel
example : blocked .issued = false := by decide +kernel
example : carry (W := Unit) ctx (.advance (some .abandon) ()) =
    .advance (some .abandon) (.user {ctx with selected := none} ()) := rfl
example : carry (W := Unit) ctx (.advance (some (.select [] [] [])) ()) =
    .advance (some (.select [] [] [])) (.user {ctx with selected := some []} ()) := rfl

end Production.Standard.Provision.Process.Driver.Tests

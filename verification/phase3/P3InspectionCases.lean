import P3InspectionRoute
import P3DriverCases

namespace Production.Inspection.Tests
open PartC
open Load.Bound.Tests (root edit load plain overrideFile)
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 45000000

-- The facts returned by these two hypothetical binding passes disagree
-- about which sites are active. Neither can affect the ordered packet list.
def cold : Facts := ⟨[],[],[],[]⟩
def warm : Facts := ⟨[("/p/main.thor",0,7)],[],[],[]⟩
def packetBytes (x : Input) (f : Facts) : Option (List (String × ThorInput.Bytes)) := do
  let .done s ← load x | none
  let typed ← assemble (prepare s) f
  return typed.packets.map fun (e,_) => (e.name,e.raw)

def backings (main : String) := some
  [("m.odin",spelling Load.Bound.Tests.nativeFile),("main.thor",spelling main),
   ("n.thor",spelling Load.Bound.Tests.migrated)]

example : packetBytes (root ["build"]) cold = backings plain := by decide +kernel
example : packetBytes (root ["run"]) warm = backings plain := by decide +kernel
example : packetBytes (root ["vet"]) cold = backings plain := by decide +kernel

def body := "package main\nmain :: proc() { x := 4 }\n"
example : packetBytes (overrideFile body) warm = backings body := by decide +kernel
example : packetBytes (root ["vet"] [⟨"/other","x.thor",spelling body⟩]) warm =
    backings plain := by decide +kernel

def repeated : Option Bool := do
  let .done s ← load (root ["build"]) | none
  let first :: _ := s.image.disk | none
  let image := {s.image with disk := first :: s.image.disk}
  return (read {s with image := image}).isSome

example : repeated = some false := by decide +kernel

def incomplete : Option Bool := do
  let .done s ← load (root ["build"]) | none
  let image := {s.image with disk := [edit "main.thor" "package main\nmain :: proc(\n"]}
  let v := prepare {s with image := image}
  return match conclude v (.done cold) with
    | .failed _ => true
    | _ => false

example : incomplete = some true := by decide +kernel
example (v : InputView) (ds : List Notice) :
    conclude v (.refused ds) = .refused ds := rfl
example (v : InputView) : conclude v .diverged = .diverged := rfl

-- Exercise the same completion step used by the worksheet. A wrong
-- local record is a model failure even if a second specialization got it
-- right. It is never converted into a user diagnostic.
def entry (useAt nameAt : Nat) (path := "/p/main.thor") (size := 1) : Binding :=
  ⟨(path,useAt,useAt+size),"write",(path,nameAt,nameAt+size),[],[],[]⟩

def accepted (body : String) (choices : List (List Binding)) : Option (List Bool) := do
  let .done s ← load (overrideFile ("package main\nmain :: proc() { " ++ body ++ " }\n")) | none
  let v := prepare s
  choices.mapM fun bs =>
    match conclude v (.done {cold with bindings := bs}) with
    | .done _ => some true
    | .failed _ => some false
    | _ => none

example : accepted "x, y := 1, 2; y, x = 3, 4" [
    [entry 44 33,entry 47 30], [entry 47 30,entry 44 33], [entry 44 30,entry 47 33],
    [entry 44 33], [], [entry 44 33,entry 47 30,entry 44 30],
    [entry 44 33,entry 47 30,entry 44 33], [entry 44 33 "/p/n.thor",entry 47 30]] =
    some [true,true,false,false,false,false,true,false] := by decide +kernel

example : accepted "x := 0; { x := x; x += 1 }; x += 1"
    [[entry 48 40,entry 58 30], [entry 48 30,entry 58 30], [entry 48 40,entry 58 40]] =
    some [true,false,false] := by decide +kernel

example : accepted "@(unused) π := 1; π = 3"
    [[entry 49 40 (size := 2)], [entry 49 40], [entry 49 30 (size := 2)]] =
    some [true,false,false] := by decide +kernel

end Production.Inspection.Tests

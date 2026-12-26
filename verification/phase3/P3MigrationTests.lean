import P3Migration
import P3PackageCases
import P3Stops

namespace Production.Standard.Packages.Migration
open PartC Flow
open ThorFrontResolve (spelling)
open RequestTests (host)
open Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def caller := include_str "fixtures/migrated/main.thor"
def helper := include_str "fixtures/migrated/helper.thor"
def tag := " /*odin-bounds*/"
def plain := substitute caller tag ""
def native := substitute helper "package main" ("package main" ++ tag)

def disk (app lib : String) : ThorShipReads.World
  | .binding "/p/." | .binding "/p" => some (.resolved "/p")
  | .listing "/p" => some (.members ["helper.thor","main.thor"])
  | .file "/p" "main.thor" => some (.data (spelling app))
  | .file "/p" "helper.thor" => some (.data (spelling lib))
  | _ => some .missing

def input (app lib : String) (act : ThorShipPlan.Action) : Input :=
  ⟨"/p",[ThorShipPlan.name act],[],[],disk app lib⟩

def result (app lib : String) : Option Flow.Answer := do
  let x := input app lib .build
  let w := Physical.effective x
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  guard ((Reference.readFile host i).isNone && (Blocks.recognize host i).isNone &&
    (Calls.recognize host i).isNone)
  let g ← probe w host i 1
  Tests.evaluate g.code

def stopping (app lib : String) : Option (Site × Nat) := do
  let z ← result app lib
  let .trapped loc "bounds" := z.result | none
  guard z.output.isEmpty
  return (loc,z.shared.owners.length)

-- Site numbers change with the marker. Both files declare package
-- main. The actual body is instantiated with T = int.
theorem fromMarked : result caller helper = Calls.Tests.prints 42 := by decide +kernel
theorem toMarked : stopping plain native = some (("/p/helper.thor",73,78),1) := by decide +kernel

def write := "package main /*odin-bounds*/\nmain :: proc() {\n a ~:= make([]int, 2)\n i := len(a) - 3\n a[i] = 1\n}\n"
def blame : Site := ("/p/main.thor",86,90)
theorem trap : Stops.trap write 100 150 = some ([],blame,1) := by decide +kernel

end Production.Standard.Packages.Migration

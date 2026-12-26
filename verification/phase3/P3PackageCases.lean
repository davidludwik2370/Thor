import P3PackageTests

namespace Production.Standard.Packages.Tests
open PartC Flow
open RequestTests (host)
open ThorFrontResolve (spelling)
open Reviewed.Tests (prepared)
open Calls.Tests (prints)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

-- The result uses the replacement at both the direct and relative
-- spelling, even though the entry file is unchanged.
def changed := "package leaf\nbump :: fn(x: int) -> int { x + 2 }\n"
def overlay := {(ask .build) with overlays := [⟨"/p/leaf","base.thor",spelling changed⟩]}
def output (d : ThorShipReads.World) (i : Origins.Prepared) := do
  evaluate (← probe d host i 4).code

example : output (Physical.effective overlay) input = prints 24 := by decide +kernel
example : output (Physical.effective overlay) input ≠ prints 21 := by decide +kernel

def edit (s : String) (flags : List String := []) (math := arithmetic) :=
  let i := {(prepared s .run) with command.flags := flags}
  output (disk s math leaf) (Reviewed.canonical i)

def substitute (text before after : String) : String :=
  let rec change : List Char → List Char
    | [] => []
    | c::cs => if (c::cs).take before.length == before.toList then
        after.toList ++ (c::cs).drop before.length
      else c::change cs
  String.ofList (change text.toList)

def byName := substitute raw "\"calc\"" "\"sdk:calc\""
example : edit byName ["-collection:sdk=/wrong","-collection:sdk=/p"] = prints 21 := by decide +kernel
example : edit byName ["-collection:sdk=/p","-collection:sdk=/wrong"] = none := by decide +kernel
example : edit byName [] = none := by decide +kernel

def hidden := substitute raw "import * \"leaf\"" "import _ \"leaf\" / bump"
example : edit hidden = prints 21 := by decide +kernel
example : edit (substitute hidden "bump(" "leaf.bump(") = none := by decide +kernel
example : edit (substitute raw "bump(" "leaf.bump(") = prints 21 := by decide +kernel
example : edit (substitute raw "bump(" "other.bump(") = none := by decide +kernel
example : edit (substitute raw "bump(" "calc.bump(") = none := by decide +kernel
example : edit (substitute raw "twice\n" "twice, absent\n") = none := by decide +kernel
example : edit (substitute raw "twice\n" "twice, twice\n") = none := by decide +kernel

-- An unanswered binding, an empty dependency and a package cycle must
-- not be mistaken for an import-free project. Check the cycle only
-- after discovery has actually completed.
def unanswered : ThorShipReads.World
  | .binding "/p/calc/../leaf" => none
  | q => w q
example : output unanswered input = none := by decide +kernel
example : output (disk raw "" leaf) input = none := by decide +kernel

def cycle : ThorShipReads.World
  | .binding "/p/leaf/../calc" => some (.resolved "/p/calc")
  | req => disk raw arithmetic ("package leaf\nimport \"../calc\"\n" ++
              "bump :: fn(x: int) -> int { calc.twice(x) }\n") req
def walk := Discovery.after cycle (requests (context host input)) input.root 5
example : walk.pending.isEmpty && walk.sources.length == 3 := by decide +kernel
example : (probe cycle host input 5).isNone := by decide +kernel
example : admits host {input with command.flags := ["-no-bounds-check"]} = false := by decide +kernel

-- The packet parser and the source reference take independent paths
-- through token and import processing. Compare edges on every read file.
def config : ThorFrontDiscovery.Image :=
  ⟨[],[],(context host input).roots,"linux","amd64",false⟩
def libraries := Imports.queue (context host input).lib config
def selected := Discovery.after w (requests (context host input)) input.root 4

theorem sameEdges : Discovery.Agrees (requests (context host input)) libraries selected.sources := by
  have all : selected.sources.all fun e =>
      requests (context host input) e == libraries e := by decide +kernel
  exact fun e h => eq_of_beq (List.all_eq_true.mp all e h)

theorem exactFiles : Discovery.discover w libraries input.root = some selected :=
  Discovery.agreement (Discovery.history _ _ _ 4) (by decide +kernel) sameEdges

example : selected.sources.map (·.dir) = ["/p","/p/calc","/p/leaf"] := by decide +kernel

-- Reading the project with the same code but without either dependency
-- is observably different. Without the second graph equality this change
-- could have been lost by a per-file membership check.
example : ¬Discovery.Agrees (requests (context host input)) (fun _ => some []) selected.sources := by
  intro h
  have bad := Discovery.agreement (Discovery.history w (requests (context host input)) input.root 4)
    (by decide +kernel) h
  have short := Discovery.atDepth (w := w) (follow := fun _ => some []) (root := input.root)
    (n := 1) rfl (Or.inl (by decide +kernel))
  have lens := congrArg (fun z : Physical.Walk => z.sources.length)
    (Option.some.inj (bad.symm.trans short))
  exact (by decide +kernel : (Discovery.after w (requests (context host input)) input.root 4).sources.length ≠
    (Discovery.after w (fun _ => some []) input.root 1).sources.length) lens

end Production.Standard.Packages.Tests

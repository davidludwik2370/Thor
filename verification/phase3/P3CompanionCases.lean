import P3MigrationTests
import P3ProjectReplay

namespace Production.Standard.Packages.Companion.Tests
open PartC Flow
open RequestTests (host)
open Calls.Tests (prints)
open Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def app := include_str "fixtures/companion/main.thor"
def lib := include_str "fixtures/companion/helper.odin"

def files (main helper : String) (name := "helper.odin") : Replay.Files :=
  [(name,helper),("main.thor",main)]

def result (main helper : String) (name := "helper.odin") : Option Flow.Answer := do
  let x := Replay.ask (files main helper name) .build
  let w := Physical.effective x
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  guard ((Reference.readFile host i).isNone && (Blocks.recognize host i).isNone)
  if let some fs := Calls.recognize host i then return ← Packages.Tests.evaluate fs
  let g ← probe w host i 1
  Packages.Tests.evaluate g.code

def negative := substitute app "count(row) - 1" "i"
def update := "store :: proc(xs: []int, i: int, v: int) { xs[i] = v }\n"
def write := substitute app "row[i] = 42" "store(row, count(row) - 1, 42)"
def window := substitute lib "return xs[i]" "return len(xs[i:])"
def add := substitute app "fetch(row, count(row) - 1)" "plus(fetch(row, count(row) - 1), count(row))"
def inc := "plus :: proc(a: int, b: int) -> int { return a + b }\n"
def trap (main helper : String) : Option (Site × Nat) := do
  let a ← result main helper
  let .trapped p "bounds" := a.result | none
  guard a.output.isEmpty
  return (p,a.shared.owners.length)

def staticRead := substitute lib "xs[i]" "xs[-1]"
def cause (lo hi : Nat) : Cause := ⟨"check","index-sequence",("/p/helper.odin",lo,hi),[]⟩

def mixed := files app lib
def invalid := files app staticRead
def staged := files (substitute app "42" "#run plus(20, 22)") (lib ++ inc)

theorem pass : Replay.trial mixed 1 150 160 = some [Blocks.newline 42] := by decide +kernel
theorem reject : Replay.causes invalid 1 = some [cause 70 72] := by decide +kernel

example : Replay.trial (files write (lib ++ update)) 1 150 160 =
    some [Blocks.newline 42] := by decide +kernel
example : Replay.trial (files app window) 1 150 160 =
    some [Blocks.newline 1] := by decide +kernel
example : Replay.trial (files add (lib ++ inc)) 1 150 160 =
    some [Blocks.newline 45] := by decide +kernel
example : Replay.causes (files app (substitute lib "xs[i]" "len(xs[-1:])")) 1 =
    some [cause 74 76] := by decide +kernel

-- Identical bytes and token locations. Only the source suffix changes.
example : result negative lib "helper.thor" = prints 42 := by decide +kernel
example : result app staticRead "helper.thor" = prints 42 := by decide +kernel
example : trap negative lib = some (("/p/helper.odin",67,72),1) := by decide +kernel
example : trap negative window = some (("/p/helper.odin",71,77),1) := by decide +kernel
example : trap (substitute write "store(row, count(row) - 1" "store(row, i") (lib ++ update) =
    some (("/p/helper.odin",169,174),1) := by decide +kernel

-- No evidence from missing files, duplicated names, wrong ordering,
-- insufficient discovery, host or execution fuel, or unsupported syntax.
example : Replay.trial mixed 0 150 160 = none := by decide +kernel
example : Replay.trial mixed 1 0 160 = some [Blocks.newline 42] := by decide +kernel
example : Replay.trial staged 1 150 160 = some [Blocks.newline 42] := by decide +kernel
example : Replay.trial staged 1 0 160 = none := by decide +kernel
example : Replay.trial mixed 1 150 1 = none := by decide +kernel
example : Replay.trial mixed.reverse 1 150 160 = none := by decide +kernel
example : Replay.trial (mixed ++ mixed) 1 150 160 = none := by decide +kernel
example : Replay.trial [("main.thor",app)] 1 150 160 = none := by decide +kernel

def accepts (f : String) : Bool := (Replay.inspect (files app f) 1).isSome
example : accepts (substitute lib "proc" "fn") = false := by decide +kernel
example : accepts (substitute lib "return xs" "xs") = false := by decide +kernel
example : accepts (substitute lib "xs[i]" "xs[**i]") = false := by decide +kernel
example : accepts (substitute lib "xs[i]" "xs[1 - 2]") = false := by decide +kernel
example : accepts (substitute lib "xs[i]" "xs[i]; return 0") = false := by decide +kernel
example : accepts (substitute lib "i: int" "xs: int") = false := by decide +kernel
example : accepts (substitute lib "i: int" "i: bool") = false := by decide +kernel
example : accepts (substitute lib "i: int" "i: $T") = false := by decide +kernel
example : accepts (substitute lib "fetch ::" "@(unused) fetch ::") = false := by decide +kernel

end Production.Standard.Packages.Companion.Tests

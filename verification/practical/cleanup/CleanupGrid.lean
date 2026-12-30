import CleanupTransferChecks
import CleanupReturnChecks

namespace Practical.Cleanup.Grid
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Order Program Cases

def bit (i k : Nat) := i.testBit k

-- Two allocated rows, two independently generated branches. The
-- successor is either an immediate exit or the shared return.
def branch (i : Nat) : Cmd :=
  let drop := if bit i 3 then later else free
  seq [bind dest (if bit i 0 then second else first),
    if bit i 1 then drop first else .skip,
    if bit i 2 then drop second else .skip,
    if bit i 4 then publish [dest] else .skip]

def delayed (i : Nat) : Cmd :=
  let start := if bit i 0 then second else first
  let replacement := if bit i 1 then second else first
  seq [one first,one second,bind dest start,
    if bit i 2 then later first else .skip,
    if bit i 3 then later second else .skip,
    .register (.bind [some dest] [replacement]),publish [dest] (bit i 4)]

def indexed (a b k i : Nat) : Cmd :=
  let row := Place.row 5
  seq [one first,one second,bind (row a) first,bind (row b) second,
    if bit i 0 then free first else .skip,if bit i 1 then free second else .skip,
    publish [row k]]

def rotation (i : Nat) : Cmd :=
  let tmp := Place.temp 0
  let name := if bit i 0 then first else tmp
  seq [one name,
    if bit i 1 then bind second name else .skip,
    if bit i 2 then .action (.relocate name 4) else .skip,
    if bit i 3 then touch second else .skip,
    if bit i 4 then later name else .skip,
    if bit i 5 then publish [name] else .skip]

def lines : IO Unit := do
  for x in [:32] do
    for y in [:32] do
      IO.println s!"branch {x} {y} {verify (pair (branch x) (branch y))}"
    IO.println s!"delayed {x} {verify (delayed x)}"
  for a in [:6] do
    for b in [:6] do
      for k in [:6] do
        for i in [:4] do
          IO.println s!"index {a} {b} {k} {i} {verify (indexed a b k i)}"
  for i in [:64] do
    IO.println s!"rotation {i} {verify (rotation i)}"

end Practical.Cleanup.Grid

#eval Practical.Cleanup.Grid.lines

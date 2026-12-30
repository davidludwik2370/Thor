import MsLowerChecks
import MsContainers
import MsDepthChecks
import MsNestedChecks
import MsCellChecks
import MsImageChecks
import MsChecked
import MsMethodChecks
import MsMirrorChecks

namespace Practical.Memory.Grid
open PartC Production Production.Standard.General
open Practical.Cleanup Program Cases
set_option autoImplicit false

def nested (bits : Nat) :=
  let row := if bits.testBit 0 then second else NestedChecks.hidden
  let cmds :=
    (if bits.testBit 1 then [bind dest row] else []) ++
    (if bits.testBit 2 then [free row] else []) ++
    (if bits.testBit 3 then [touch row] else []) ++
    (if bits.testBit 4 then [later row] else []) ++
    (if bits.testBit 5 then [publish [first]] else [free first])
  NestedChecks.check row cmds

def tableRead (bits : Nat) :=
  let s := StorageChecks.data
  let t := StorageChecks.span
  let a := StorageChecks.rooted
  let k := if bits.testBit 0 then t else s
  let raw := StorageChecks.db
  let op := if bits.testBit 1 then Table.write raw a 5 none else raw
  let next := Table.putAt op a 5 ⟨[k],[]⟩
  let ws := (if bits.testBit 2 then [Practical.Storage.Checks.payload.1] else []) ++
    (if bits.testBit 3 then [Practical.Storage.Checks.outer.1] else [])
  let h := Production.Standard.Arena.after Practical.Storage.Checks.outer.2 ws
  let header := if bits.testBit 4 then StorageChecks.copied else a
  Table.lookupOK h header [k] (next header.window.base 5).toList

def exit (bits : Nat) :=
  let read := FragmentChecks.delayed (if bits.testBit 0 then dest else first)
  let old := if bits.testBit 1 then first else second
  let new := if bits.testBit 2 then first else second
  let registered := if bits.testBit 3 then [read,later old] else [later old,read]
  FragmentChecks.run ([one first,one second,bind dest first] ++ registered ++
    [bind first new] ++ (if bits.testBit 4 then [.jump .returning] else []))

def lines : IO Unit := do
  Mirror.rows "MsCases.txt"
  Containers.rows "MsContainers.txt"
  for mask in [:128] do
    IO.println s!"lowered {mask} {LowerChecks.result mask}"
  for mask in [:32] do
    IO.println s!"table {mask} {tableRead mask}"
    IO.println s!"exit {mask} {exit mask}"
  for bits in [:64] do
    IO.println s!"nested {bits} {nested bits}"
  for atByte in [:18] do
    for count in [:18] do
      IO.println s!"choices {atByte} {count} {Cells.permits CellChecks.useA atByte count} {Cells.permits CellChecks.useB atByte count}"

end Practical.Memory.Grid
#eval Practical.Memory.Grid.lines

import StorageTypeChecks
import StorageContainerChecks

-- Independent finite comparisons in storage_proof.py. The kernel proof
-- inventory does not count executions of this program as theorems.
namespace Practical.Storage.Grid
open Production
open Practical.Storage.Checks Operations
set_option autoImplicit false

def states : List Branch :=
  [observe compact.2.1 listRef,observe failed.2.1 listRef,observe moved listRef,
   observe moved current,observe moved row,
   observe (Standard.Flow.reissue moved payload.1.base 7) row,
   observe (retire moved payload.1.base) current,
   observe (retire moved payload.1.base) row]

def lines : IO Unit := do
  for x in states do
    for y in states do
      for z in states do
        let arms := [x,y,z]
        for split in [false,true] do
          let ok := arms.all (fun e => pass (idOf e.state.access) (slots arms split))
          IO.println s!"branch {ok}"
  for used in [0,8,16,32,40] do
    for index in [:6] do
      for n in [:6] do
        for align in [0,1,4,8,16] do
          for wr in [false,true] do
            let x := {buf with used := used}
            let place := portion x binder ⟨8,align⟩ (used / 8) index n wr
            let ok := Typed.ready moved x && place.isSome
            IO.println s!"range {ok}"
  for a in [:4] do
    for b in [:4] do
      for drop in [false,true] do
        let ws := [some (TypeChecks.write a 91),if drop then none else some (TypeChecks.write b 92)]
        for i in [:4] do
          let cell := (TypeChecks.peek ws i).getD 256
          let prev := (TypeChecks.peek [] i).getD 256
          IO.println s!"write {prev} {cell}"

end Practical.Storage.Grid

#eval Practical.Storage.Grid.lines

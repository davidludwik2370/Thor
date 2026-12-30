import MsTable
import MsGrowth
import StorageResizeChecks

namespace Practical.Memory.StorageChecks
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Lifetime History.SourcePlace.Calls.Replay
open Practical.Cleanup Program Practical.Storage
set_option autoImplicit false
open Inspect Checks
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def rooted : Handle := issued outer.1 3
def copied : Handle := {rooted with window := {rooted.window with owner := none,mutable := false}}
def data : Slice := ⟨issued payload.1 2,0,1⟩
def span : Slice := ⟨rooted,0,1⟩
def item : Table.Slot := ⟨[data],[span]⟩
def db : Table.DB := Table.write (fun _ _ => none) rooted 5 (some item)
def slot := Table.putAt db copied 5 ⟨[span],[data]⟩
def liveTable (h : Heap) := Table.lookupOK h copied [span] (slot rooted.window.base 5).toList

-- snapshots
#guard liveTable outer.2 &&
  !liveTable (Arena.after outer.2 [payload.1]) &&
  !liveTable (Arena.after outer.2 [outer.1]) &&
  !liveTable (reissue outer.2 payload.1.base 7) &&
  !liveTable (reissue outer.2 outer.1.base 9) &&
  ok (Arena.after outer.2 [outer.1]) data &&
  ok (Arena.after outer.2 [payload.1]) span

-- mapSlots
#guard slot rooted.window.base 5 == some ⟨[data],[data]⟩ &&
  slot rooted.window.base 6 == none &&
  Table.write slot copied 5 none rooted.window.base 5 == none &&
  Table.write slot copied 6 none rooted.window.base 5 == some ⟨[data],[data]⟩ &&
  Table.write slot data.ptr 5 none rooted.window.base 5 == some ⟨[data],[data]⟩

-- relocated
#guard ok moved data && !ok moved span &&
  ok compact.2.1 span && ok failed.2.1 span && ok moved ⟨issued replacement 3,0,32⟩ &&
  !ok failed.2.1 ⟨rooted,16,1⟩ &&
  !Table.lookupOK moved copied [data] [] &&
  Table.lookupOK moved (issued replacement 3) [data] [item] &&
  !item.payload.all (ok moved)

end Practical.Memory.StorageChecks

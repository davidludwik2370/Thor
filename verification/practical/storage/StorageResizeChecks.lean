import StorageCheckpoint
import StorageWrites

namespace Practical.Storage.Checks
open PartC Production.Standard.General.Lifetime
open Production hiding Route
open Production.Standard.General hiding origin
open Practical.Own
open Production.Standard.General.Resolved.Core.Transfer.Lists
open Production.Standard.General.History.SourcePlace.Calls.Rows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def start : Heap := ⟨⟨[],[],[],[],[],[]⟩,1⟩
def site : Site := ("store.thor",1,2)
def binder : Slot := slot (site,[]) false 1
def payload := claim start 2 7 (Pilot.encode 42)
def bits := (physical payload.1).getD Space.vacant
def outer := claim payload.2 3 9 bits
def row := title binder [] payload.1
def listRef := title binder [] outer.1
def compact := Space.reserve outer.2 (some outer.1) bits 16 (some 3)
def failed := Space.reserve outer.2 (some outer.1) bits 32 none
def grown := Space.reserve outer.2 (some outer.1) bits 32 (some 3)
def moved := grown.2.1
def replacement := grown.2.2.1.getD outer.1
def current := title binder [] replacement

theorem packed :
    History.Origins.Storage.load outer.2 outer.1 [payload.1] = some bits ∧
    History.Origins.Storage.load moved replacement [payload.1] = some grown.2.2.2 ∧
    History.Origins.Storage.load moved outer.1 [payload.1] = none ∧
    History.Origins.Storage.load moved replacement [replacement] = none := by decide +kernel

theorem row_retained :
    (readAt outer.2 site outer.1 0 payload.1).isSome ∧
    readAt moved site replacement 0 payload.1 = readAt outer.2 site outer.1 0 payload.1 ∧
    readAt moved site outer.1 0 payload.1 = none ∧
    readAt moved site replacement 0 {payload.1 with owner := some 8} = none ∧
    readAt moved site replacement 1 payload.1 = none := by decide +kernel

theorem grow_outcomes :
    compact = (true,outer.2,some outer.1,bits) ∧ failed = (false,outer.2,some outer.1,bits) ∧
    replacement.base.object = outer.1.base.object ∧ idOf current ≠ idOf listRef ∧
    (selected moved current).life (idOf current) = .live ∧
    (selected moved listRef).life (idOf listRef) = .dead ∧
    (selected moved row).life (idOf row) = .live := by decide +kernel

def slots (branches : List Branch) (keep : Bool) :=
  summarize branches allow (fun _ _ _ => keep) (.next,none)
def pass (o : Owner) : Slots Facts → Bool
  | .empty => false
  | .one a => a.permits o
  | .two a b => a.permits o && b.permits o

def good := [observe compact.2.1 listRef,observe moved row,observe moved current]
def bad := [observe compact.2.1 listRef,observe moved row,observe moved listRef]

theorem late_arms :
    pass (idOf listRef) (slots good true) ∧ pass (idOf listRef) (slots good false) ∧
    pass (idOf current) (slots good false) ∧ pass (idOf row) (slots good false) ∧
    ¬pass (idOf listRef) (slots bad true) ∧ ¬pass (idOf listRef) (slots bad false) ∧
    ¬pass (idOf listRef) (slots bad.reverse true) := by decide +kernel

theorem reticket :
    let k := Standard.Flow.reissue outer.2 payload.1.base 7
    let now := title binder [] (Standard.Flow.successor payload.1 7)
    idOf row ≠ idOf now ∧
    (selected k row).life (idOf row) = .dead ∧ (selected k now).life (idOf now) = .live ∧
    (selected k listRef).life (idOf listRef) = .live ∧
    readable k payload.1 0 8 = readable outer.2 payload.1 0 8 := by decide +kernel

theorem empty_presence :
    let q := claim start 0 0 Space.vacant
    let a := title binder [] q.1
    (selected start a).life (idOf a) = .dead ∧ (selected q.2 a).life (idOf a) = .live ∧
    (selected (retire q.2 q.1.base) a).life (idOf a) = .dead ∧
    (readable q.2 q.1 0 0).isSome ∧ (readable q.2 q.1 0 1).isNone := by decide +kernel

def buf : RegionView := ⟨current,16,8,127⟩
def ints : Production.Standard.General.Source.Raw.Objects.Size := ⟨8,8⟩
def half := portion buf binder ints 2 1 1 false

theorem geometry :
    half.isSome ∧ (half.map fun a => a.path.allocation.base.offset) = some 8 ∧
    (half.bind fun a => portion a binder ints 1 0 1 true) = none ∧
    portion buf binder ints 2 2 1 false = none ∧
    (portion buf binder ints 2 2 0 false).isSome ∧
    portion buf binder ints 4 2 1 true = none ∧
    (projectAt buf binder [] 1 ints false).isNone ∧
    (projectAt buf binder [] 0 ⟨8,16⟩ false).isNone ∧
    (projectAt buf binder [] 0 ⟨8,0⟩ false).isNone := by decide +kernel

theorem products :
    scaled 7 9 63 = some 63 ∧ scaled 8 8 63 = none ∧ scaled 0 64 63 = some 0 ∧ scaled 64 0 63 = some 0 ∧
    (portion {buf with used := 0} binder ⟨0,1⟩ 3 3 0 true).isSome ∧
    (portion {buf with used := 0} binder ⟨0,1⟩ 3 3 1 true).isNone := by decide +kernel

theorem partial_store :
    let rhs : Value := ⟨"byte",[3],[(0,outer.1.base)]⟩
    (overwrite 8 bits 1 rhs).references = [] ∧
    (overwrite 8 bits 8 rhs).references = bits.references ∧
    (overwrite 8 bits 5 Space.vacant).references = bits.references ∧
    (writeWindow 8 moved replacement 32 rhs).isNone ∧
    (writeWindow 8 moved outer.1 0 rhs).isNone ∧
    (writeWindow 8 moved replacement 0 rhs).isSome := by decide +kernel

end Practical.Storage.Checks

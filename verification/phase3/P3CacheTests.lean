import P3CacheInterface

/- Small dependency computations exercise order, multiplicity, negative
   observations, adaptive queries and disk traffic independently. -/
namespace Production.Extraction.Replay.Cases
open Journal ThorShipReads ThorShipStore
open ThorInput (Bytes)
set_option autoImplicit false

def unitKey : Key := (.parser,"unit")
def lib : Query := .binding "lib"
def location : Query × Value := (lib,.resolved "/d")
def file : Query × Value := (.file "/d" "a",.data [7])

def lookup : ThorShipStore.Program Bytes := fun k =>
  if k ≠ unitKey then .fail else
  .ask lib fun
    | .missing => .done []
    | .resolved path => .ask (.file path "a") fun
      | .data bs => .ask lib (fun _ => .done bs)
      | _ => .fail
    | _ => .fail

def observed : Trace := [location,file,location]
def good : Packet Bytes := (unitKey,[7],observed)
def short : Packet Bytes := (unitKey,[7],[location,file])

theorem completeReads : validPacket lookup good := by unfold validPacket; decide +kernel
theorem missingRead : ¬validPacket lookup short := by unfold validPacket; decide +kernel
example : ¬validPacket lookup (unitKey,[8],observed) := by unfold validPacket; decide +kernel
example : ¬validPacket lookup ((.arena,"unit"),[7],observed) := by unfold validPacket; decide +kernel
example : ¬validPacket lookup (unitKey,[7],[location,file,(lib,.missing)]) := by
  unfold validPacket; decide +kernel
example : ¬validPacket lookup (unitKey,[7],[file,location,location]) := by
  unfold validPacket; decide +kernel
example : ¬validPacket lookup (unitKey,[7],observed ++ [file]) := by
  unfold validPacket; decide +kernel
example : ¬validPacket lookup (unitKey,[7],[(lib,.resolved "/other"),file,(lib,.resolved "/other")]) := by
  unfold validPacket; decide +kernel
example : validPacket lookup (unitKey,[],[(lib,.missing)]) := by unfold validPacket; decide +kernel
example : ¬validPacket lookup (unitKey,[],[]) := by unfold validPacket; decide +kernel
example : ¬validPacket lookup (unitKey,[],[(lib,.data [])]) := by unfold validPacket; decide +kernel

-- This bad packet gives the right answer on the recorded world, but
-- misses a repeated read. Even publishing it without looking it up
-- violates the original claim.
theorem unused : ¬admissibleWrites lookup (fun _ => some short) empty (packetHistory [1]) := by
  intro writes
  exact missingRead (recover.mp (writes.2.2.1 [1] short (by simp [change,stage]) rfl))

def decode : Decode Bytes := fun raw => if raw = [1,2] then some good else none
theorem accepted : Local lookup decode := by
  intro raw packet hit
  simp [decode] at hit
  exact hit.2 ▸ completeReads

def overlap : List PartC.Edit :=
  [.beginWrite "s" 0,.chunk 0 [1],.beginWrite "s" 1,.chunk 1 [9],
   .chunk 0 [2],.commit "s" 0,.restart,.commit "s" 1]
example : admissibleWrites lookup decode empty overlap := editsOK accepted _ _
example : Journal.read decode (overlap.foldl change empty) "s" unitKey (recorded observed) =
    some [7] := by decide +kernel
example : Journal.read decode (overlap.foldl change empty) "s" unitKey
    (recorded [location,(file.1,.data [8]),location]) = none := by decide +kernel
example : Journal.read decode (overlap.foldl change empty) "s" (.arena,"unit") (recorded observed) =
    none := by decide +kernel

end Production.Extraction.Replay.Cases

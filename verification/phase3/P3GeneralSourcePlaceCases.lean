import P3GeneralPlaceTraffic
import P3GeneralRowDeliveryCases

namespace Production.Standard.General.History.SourcePlace.Tests
open PartC Resolved.Core.Transfer.Tests
set_option autoImplicit false
set_option maxRecDepth 6000

def word : Representation Ground := ⟨.native "int","int",8⟩
def raw : Cell word := ⟨start.1,rfl⟩
def first := General.slot (input,[]) false 1
def shadow := General.slot (input,[]) false 2
def specialization := General.slot (input,[("N",Pilot.encode 4)]) false 1

def owner (a : Authority) (n : Nat) : Option (Held word) :=
  acquire start.2 (input,[]) false n raw a

def views (atUse : Heap) : Option (List Bool) := do
  let x ← owner (fun _ => none) 1
  let y ← project x shadow [.item 0] 0 word true
  let z ← project y specialization [] 0 word false
  let env := [[("n",shadow)],[("n",first)]]
  let r ← find env [(first,x),(shadow,y)] "n"
  let q := (route r).allocation
  let op : Vetting.Access := .read q 0 8
  let step : Row := ⟨some input,atUse,some op,atUse,[route r]⟩
  return [r.place.home == shadow, (route y).lineage == [first],
    (route z).lineage == [shadow,first], (route z).allocation.mutable,
    (find env [(first,x)] "n").isSome, (find env [(shadow,x)] "n").isSome,
    Flow.passes atUse (some op), Recorded.identified step,
    (acquire atUse (input,[]) false 1 raw (fun _ => none)).isSome]

theorem ticket :
    views start.2 = some [true,true,true,false,false,false,true,true,true] ∧
    views h = some [true,true,true,false,false,false,true,false,false] ∧
    views (retire start.2 start.1.base) =
      some [true,true,true,false,false,false,false,false,false] := by decide +kernel

def protectedView : Option (List Bool) := do
  let x ← owner (fun xs => if xs = [.field other] then some other else none) 1
  let a ← project x first [.field other] 0 word true
  let b ← project a shadow [] 0 word true
  return [(route x).allocation.mutable,(route a).allocation.mutable,
    (route b).allocation.mutable,(project x first [.backing] 0 word true).isSome,
    (project x first [.item 1] 8 word true).isSome]

theorem permissions : protectedView = some [true,false,false,false,false] := by decide +kernel

-- Identical loads at a common helper site cannot disambiguate two
-- source activations or two different generic substitutions.
theorem distinguish (x : Held word) (next : Value → Unit) :
    (∀ b ∈ [shadow,specialization], ¬∃ decoder : Flow.Instruction Unit → Slot,
      decoder ((withHome x first).place.fetch other next) = first ∧
      decoder ((withHome x b).place.fetch other next) = b) := by
  intro b member
  apply noDecoder
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl <;> decide +kernel

end Production.Standard.General.History.SourcePlace.Tests

import P3GeneralCrossBacking
import P3GeneralRowDeliveryCases

namespace Production.Standard.General.History.SourcePlace.Calls.BackingTests
open PartC Control Lifetime Resolved.Core Resolved.Core.Transfer.Tests
set_option autoImplicit false

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def header (ticket : Nat) (frozen : Bool) : Held SliceHeader :=
  ⟨⟨General.slot (input,[]) false 1,[.item 1],⟨part,rfl⟩,
    fun path => if frozen && path.contains .backing then some input else none⟩,ticket,[]⟩

def follow (change : Heap → Heap) (r : Transfer.Receipt := q)
    (ticket : Nat := 4) (frozen : Bool := false) : Option AccessPath := do
  let bytes ← copied
  let cell := claim h 53 4 bytes
  let v ← backing (change cell.2) (header ticket frozen) r
  location v

def permissions (frozen : Bool) := do
  let a ← follow id q 4 frozen
  return (a.path == [Projection.item 1,Projection.backing] && a.epoch == some 8 &&
    a.allocation.base == start.1.base && a.allocation.owner.isNone,a.allocation.mutable)

theorem separateTickets :
    permissions false = some (true,true) ∧
    permissions true = some (true,false) ∧
    follow id q 8 = none ∧ follow id {q with ticket := 4} = none := by decide +kernel

theorem eitherExpired :
    follow (fun k => retire k box.1.base) = none ∧
    follow (fun k => retire k start.1.base) = none ∧
    follow (fun k => Flow.reissue k box.1.base 4) = none ∧
    follow (fun k => Flow.reissue k start.1.base 8) = none ∧
    follow id {q with atSlot := {dest with offset := 0}} = none ∧
    follow id {q with bytes := 16} = none := by decide +kernel

end Production.Standard.General.History.SourcePlace.Calls.BackingTests

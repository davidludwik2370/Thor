import P3GeneralRowDelivery
import P3GeneralRowTransferCases

namespace Production.Standard.General.Resolved.Core.Transfer.Tests
open PartC Control
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 25000000

def box := claim start.2 53 4 storage
def part : Window := ⟨dest,16,true,none⟩
def whereTo := freeze box.2 part
def input : Site := ("source.thor",6,9)
def other : Site := ("source.thor",10,14)
def slot : Contracts.Component := ⟨"slot",input,.emptySlot⟩
def table : Contracts.Component := ⟨"rows",input,.list⟩

def submit (dst : Contracts.Component) (events : List Contracts.Rows.Event)
    (fromSlot : Slot := whereTo) (heap := box.2) (w := start.1) :=
  route [(input,fromSlot)] dst heap w events

def reading (a : Option (Heap × Option Receipt)) : Option (Bool × Option Window × Bool) := do
  let (k,r) ← a
  let out := r.bind (recover whereTo k)
  return (Flow.endable k start.1,out,k.shared.objects.lookup start.1.base == some (Pilot.encode 42))

theorem physical :
    reading (submit slot [.put input]) = some (false,some q.owner,true) ∧
    reading (submit slot []) = some (true,none,true) ∧
    reading (submit table [.append input false,.append input true]) =
      some (false,some q.owner,true) ∧
    reading (submit table [.append input false,.append input false]) =
      some (true,none,true) := by decide +kernel

theorem bindings :
    (submit slot [.put other]).isSome = false ∧
    (submit slot [.put input,.put input]).isSome = false ∧
    (submit slot [.append input true]).isSome = false ∧
    (submit table [.append other false,.append input true]).isSome = false ∧
    (submit table [.append input true,.append input false]).isSome = false ∧
    (submit {slot with binder := other} [.put other]).isSome = false := by decide +kernel

def clobber := claim ⟨Literal.initial,1⟩ 33 0 ⟨"int[2]",List.replicate 16 0,[]⟩
theorem sourceAndSlot :
    (submit slot [.put input] whereTo box.2 (Fixed.borrow start.1)).isSome = false ∧
    (submit slot [.put input] whereTo (retire box.2 box.1.base)).isSome = false ∧
    (submit slot [.put input] whereTo (Flow.reissue box.2 box.1.base 4)).isSome = false ∧
    (submit slot [.put input] (freeze box.2 (Fixed.protect part))).isSome = false ∧
    (submit slot [.put input] (freeze box.2 {part with size := 15})).isSome = false ∧
    (submit slot [.put input] (freeze clobber.2 clobber.1) clobber.2 clobber.1).isSome =
      false := by decide +kernel

def later (changeHeap : Heap → Heap) : Option Window := do
  let (k,some r) ← submit slot [.put input] | none
  recover whereTo (changeHeap k) r

theorem stalePlace :
    later id = some q.owner ∧
    later (fun k => retire k box.1.base) = none ∧
    later (fun k => retire k start.1.base) = none ∧
    later (fun k => Flow.reissue k box.1.base 4) = none ∧
    later (fun k => Flow.reissue k start.1.base 8) = none ∧
    later (fun k => (replaceBlock k box.1.base 53 4 storage).2) = none := by decide +kernel

def runHelper (name : String) : Option (List (Option Bool × Option Window)) := do
  let p ← Packages.RowExample.atName name
  let [] ← Contracts.Rows.audit p | none
  let [d] := p.obligations | none
  let dst ← d.destination
  let paths ← Contracts.Rows.exits p
  paths.mapM fun x => do
    let (k,r) ← route [(dst.binder,whereTo)] dst box.2 start.1 (x.actions d.input.binder)
    return (x.value,r.bind (recover whereTo k))

theorem fromBody :
    runHelper "put" = some [(some false,none),(some true,some q.owner)] ∧
    runHelper "push" = some [(some false,none),(some true,some q.owner)] := by decide +kernel

end Production.Standard.General.Resolved.Core.Transfer.Tests

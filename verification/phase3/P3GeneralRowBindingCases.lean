import P3GeneralRowBindingCommit
import P3GeneralRowDeliveryCases

namespace Production.Standard.General.Resolved.Core.Transfer.Binding.Tests
open PartC Control Transfer.Tests
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 45000000

def place (access : Authority) : Located header :=
  ⟨General.slot (other,[]) false 9,[.item 1],⟨part,rfl⟩,access⟩

def pointer := address box.2 (place (fun _ => none))
def protectedPlace := address box.2 (place (fun path => if path = [.item 1] then some other else none))

def actuals (s : Transfer.Slot := pointer) (w := start.1) : List (List (Actual Bool)) :=
  [[.other true],[.payload w],[.target s]]

def positions := [[2],[1],[0]]

def sample (positions : List (List Nat)) (parts : List (List (Actual Bool)))
    (h := box.2) (name := "put") : Option Pair := do
  let p ← Packages.RowExample.atName name
  let [d] := p.obligations | none
  enter p d [] 11 h positions parts []

theorem direct :
    sample positions (actuals pointer) = some ⟨start.1,whereTo⟩ ∧
    sample [[0],[1],[2]] (actuals pointer).reverse = some ⟨start.1,whereTo⟩ ∧
    sample [[2,1],[0]] [[.other true,.payload start.1],[.target pointer]] =
      some ⟨start.1,whereTo⟩ := by decide +kernel

theorem mismatch :
    sample [[2],[1],[1]] (actuals pointer) = none ∧
    sample [[2],[0],[1]] (actuals pointer) = none ∧
    sample [[2],[1],[3]] (actuals pointer) = none ∧
    sample [[2,1],[0]] (actuals pointer) = none ∧
    sample [[1],[0]] [[.payload start.1],[.target pointer]] box.2 "push" = none :=
  by decide +kernel

theorem blocked :
    sample positions (actuals protectedPlace) = none ∧
    sample positions (actuals pointer (Fixed.borrow start.1)) = none ∧
    sample positions (actuals pointer) (Flow.reissue box.2 box.1.base 4) = none ∧
    sample positions (actuals pointer) (Flow.reissue box.2 start.1.base 7) = none ∧
    sample positions (actuals pointer) (retire box.2 box.1.base) = none ∧
    sample positions (actuals pointer) (retire box.2 start.1.base) = none :=
  by decide +kernel

def outcomes : Option (List (Option Bool × Bool × Option Window)) := do
  let p ← Packages.RowExample.atName "put"
  let [] ← Contracts.Rows.audit p | none
  let [d] := p.obligations | none
  let dst ← d.destination
  let paths ← Contracts.Rows.exits p
  paths.mapM fun path => do
    let flag ← path.value
    let pair ← enter p d [] 11 box.2 positions [[.other flag],[.payload start.1],[.target pointer]] []
    let (k,receipt) ← route [(dst.binder,pair.slot)] dst box.2 pair.owner (path.actions d.input.binder)
    return (path.value,Flow.endable k pair.owner,receipt.bind (recover pair.slot k))

theorem results :
    outcomes = some [(some false,true,none),(some true,false,some q.owner)] := by decide +kernel

def duplicate : Bool :=
  let location := General.slot (input,[]) false 7
  let declaration : Linking.Formal Ground := ⟨"dst",input,{type := .pointer false header.source}⟩
  let first : Local Bool := ⟨declaration,location,.target pointer⟩
  let second : Local Bool := ⟨{declaration with name := "other"},location,.other false⟩
  (find [first,second] input).isSome

theorem unique : duplicate = false := by decide +kernel

end Production.Standard.General.Resolved.Core.Transfer.Binding.Tests

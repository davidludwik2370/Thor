import CallContracts
import CleanupHandoffChecks
import CleanupEmit

namespace Practical.Calls.ContractChecks
open PartC Production Production.Standard Production.Standard.General
open Lifetime History Agreement Agreement.Cases
open Practical.Cleanup.HandoffChecks
set_option autoImplicit false

def request (kind : Production.Standard.Contracts.Kind) :
    Production.Standard.Contracts.Summary :=
  ⟨[⟨given,⟨kind,["value"],none,("contract",1,0)⟩,none⟩],[]⟩

def site : Contracts.Site := ⟨answerFlag.call,4,some answerFlag⟩
def ordinary : Frame := ⟨pair.2,pair.2,[],[],none,[src],[]⟩
def ordinarySite := {site with observed := none}
def check (kind : Production.Standard.Contracts.Kind) :=
  Contracts.accept (request kind) ordinarySite

def write : Row := ⟨none,pair.2,some (.write pair.1 0 1),pair.2,[x]⟩
def writing : Frame := {ordinary with body := [write]}
def second := {src with component := out}
def also (k : Production.Standard.Contracts.Kind) :
    Production.Standard.Contracts.Summary := ⟨(request k).demands ++
  [⟨out,⟨.read,["other"],none,("contract",2,0)⟩,none⟩],[]⟩

-- loans
#guard check .read ordinary && !check .read writing && check .write writing &&
  check .exclusive writing && !check .write {ordinary with inputs := []} &&
  !check .read {ordinary with inputs := [src,src]} &&
  !check .write {ordinary with inputs := [{src with path :=
    {x with allocation := {pair.1 with mutable := false}}}]} &&
  Contracts.accept (also .read) ordinarySite {ordinary with inputs := [src,second]} &&
  !Contracts.accept (also .exclusive) ordinarySite {ordinary with inputs := [src,second]}

def charged : Row := ⟨none,finalHeap,some (.release moved.allocation),
  retire finalHeap moved.allocation.base,[moved]⟩
def released := {frame with later := [charged]}
def conditional := Contracts.accept summary site

-- ownership
#guard conditional released && !conditional frame && !conditional {released with later := [charged,charged]} &&
  !conditional {released with before := finalHeap} &&
  !conditional {released with body := []} &&
  !conditional {released with outputs := [(out,x)]} &&
  !conditional {released with later := [{charged with routes := []}]} &&
  !conditional {released with later := [{charged with routes := [x]}]}

-- staleGuard
#guard !conditional {released with flag := none} &&
  !conditional {released with flag := some {answerFlag with revision := 1}} &&
  !conditional {released with flag := some {answerFlag with value := false}} &&
  !Contracts.accept summary {site with serial := 5} released &&
  !Contracts.accept summary {site with call := ("elsewhere",1,0)} released

def skipped := {ordinary with flag := some {answerFlag with value := false}}
def guarded := {summary with returns := []}
-- fallback
#guard Contracts.accept guarded {site with observed := skipped.flag} skipped &&
  !Contracts.accept guarded site {skipped with flag := some answerFlag} &&
  !Contracts.accept guarded ordinarySite ordinary

def view : AccessPath := ⟨answerFlag.result,[],{pair.1 with owner := none,mutable := false},
  x.epoch,[x.localSlot]⟩
def viewing := {ordinary with outputs := [(out,view)]}
def read : Row := ⟨none,pair.2,some (.read view.allocation 0 1),pair.2,[view]⟩
def borrow := {request .read with returns :=
  [⟨out,⟨.returnView,["value"],none,("v",1,0)⟩,.view [given]⟩]}
def protect := Contracts.accept borrow ordinarySite

-- provenance
#guard protect {viewing with later := [read,paid]} &&
  !protect {viewing with later := [paid,read]} &&
  !protect {viewing with outputs := [(out,{view with lineage := []})]} &&
  !protect {viewing with outputs := [(out,{view with epoch := some 1})]} &&
  !protect {viewing with outputs := [(out,x)]} &&
  !protect {viewing with outputs := []}

theorem accepted : Agreement.Holds (request .read) ordinary ∧
    accounts (request .read) ordinary [] := by
  let labels := Practical.Cleanup.Program.labels
  let q := Practical.Cleanup.Program.beginAt pair.2 {} .skip
  have hit := Contracts.recorded (paths := labels.paths)
    (site := ordinarySite) (s := request .read) (ports := ⟨[src],[],none⟩)
    (q := q) (enter := q) (last := q) (.done _) (.done _) (by exact (show check .read ordinary from by decide +kernel))
  exact ⟨hit.1,hit.2.1⟩

end Practical.Calls.ContractChecks

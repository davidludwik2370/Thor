import FnReturn
import CallExampleChecks

namespace Practical.CheckedFn.JoinChecks
open PartC Production Production.Standard Production.Standard.General
open Flow History Safety Practical.Cleanup Order Program Cases Practical.Calls Example
open Splice
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

def prior : Cmd := seq [one second,.choose (touch first) .trap]
def finishBoth : Cmd := seq [touch dest,free dest,touch second,free second]
def script (body : Cmd) (rest : Cmd) : Script :=
  ⟨body,use,⟨[second],fun _ => dest,rest,48,false⟩,both,48⟩
def good := script prior finishBoth

-- The binder copied into slot one still has both generic targets.
-- The second target publishes a copy. The old owner remains live.
theorem accepts : check good args := by decide +kernel

theorem eitherChild {xs q i vs}
    (ran : reaches good args xs q)
    (done : perform machine q.1 (machine.next q.2 i) = .inl (.returned vs)) :
    ∃ x k, Bound good args xs q x k ∧
    ∀ n, n = 1 ∨ n = 2 → ∃ r, Returning.Invoked good args xs q x k (key n) r := by
  obtain ⟨a,k,link⟩ := linked accepts ran done
  refine ⟨a,k,link,?_⟩
  intro n valid
  have actual : Targets.Eval use.env use.expr (some (key n)) := by
    rcases valid with rfl|rfl
    · exact .save (.left .value) (.save (.read rfl) (.save .value (.read rfl)))
    · exact .save (.right .value) (.save (.read rfl) (.save .value (.read rfl)))
  have chosen := (alternatives link _).mpr actual
  obtain ⟨r,hit,_⟩ := target link chosen
  exact ⟨r,link,chosen,hit⟩

-- lostBranch
#guard !(check {good with cat := catalog [node 1]} args) &&
  !(check {good with cat := catalog [node 2]} args) &&
  !(check {good with use := {use with expr := .unknown}} args)

-- lostDebt
#guard !(check (script prior (seq [touch dest,free dest])) args) &&
  !(check (script prior (free second)) args) &&
  !(check (script prior (seq [bind second dest,free dest])) args)

-- missingResume
#guard !(check {good with site := {good.site with fuel := 0}} args) &&
  !(check (script prior (.choose finishBoth (free second))) args) &&
  !(check (script prior (.thenDo finishBoth (touch dest))) args)

-- beforeTrap
#guard check (script prior (.choose .trap finishBoth)) args &&
  !(check (script (.choose prior (seq [one second,bind dest second,free second,touch dest,.trap]))
    finishBoth) args) &&
  !(check (script prior (.choose finishBoth (seq [free second,touch second,.trap]))) args)

-- noFallthrough
#guard !(check (script (.jump .returning) finishBoth) args) &&
  !(check (script (.choose prior (.jump .returning)) finishBoth) args) &&
  !(check {good with use := {use with active := false}} args) &&
  !(check good expired)

def nilUse := {use with expr := .choose captured (.literal none)}
-- nilPath
#guard check {good with use := nilUse} args &&
  !(check {good with use := {nilUse with guarded := false}} args) &&
  !(check {good with use := nilUse,cat := catalog [node 1]} args)

-- staticAndDynamicNil
#guard !(check {good with use := {use with expr := .literal none}} args) &&
  !(check {good with use := {use with expr := .bind (.literal none) (.slot 0)}} args) &&
  check {good with use := {use with env := [none],expr := .slot 0}} args &&
  !(check {good with use := {use with env := [none],expr := .slot 0,guarded := false}} args)

def stale := seq [one second,bind dest second,free second]
def header (inspect read otherReads : Bool) : Script :=
  let arm := if read then touch first else .skip
  let cmd : Cmd := seq [.choose .skip arm,one second,publish [second]]
  let r := {node 2 with code := {cmd,inspected := inspect}}
  let table := catalog [if otherReads then node 1 else {node 1 with code := {cmd := .trap}},r]
  {good with before := stale,site := {good.site with inputs := [dest],rest := free dest},cat := table}

-- conditionalRead
#guard check (header true false false) args &&
  !(check (header true true false) args) &&
  !(check (header false false false) args) &&
  !(check (header true false true) args)

end Practical.CheckedFn.JoinChecks

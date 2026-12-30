import MsStackChecks

namespace Practical.Memory.NestedChecks
open PartC Production Production.Standard
open Production.Standard.General hiding origin
open History Safety Flow Practical.Cleanup Program Publication Practical.Calls
open Cases Practical.Memory.Stack Practical.CheckedFn
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def inner := claim empty 2 0 (payload 8)
def outer := claim inner.2 3 0 (pointer (issued inner.1 2))
def rows : Proposal := ⟨[⟨[0,0],⟨outer.1,outer.1⟩⟩,⟨[0,0,0],⟨inner.1,inner.1⟩⟩],
  outer.2,[value (.allocation (issued outer.1 3))]⟩
def hidden := Place.temp 1
def check (row : Place) (cmds : List Cmd) :=
  let k : Resume.Caller := ⟨empty,[],{},fun p => if p == [0,0] then first else row,seq cmds,64,false⟩
  Review.check (Resume.policy k) empty k.fuel
    (beginAt rows.caller (Install.slots k rows) k.rest) (Install.bills k rows)

-- linked
#guard Publication.accepts empty outer.2 rows.results [] rows &&
  !(Publication.accepts empty outer.2 rows.results [] {rows with links := rows.links.take 1}) &&
  !(Publication.accepts empty outer.2 rows.results [] {rows with caller := retire outer.2 inner.1.base})

-- unseen
#guard check hidden [free first] && !check second [free first] &&
  !check hidden [bind second hidden,free first] &&
  check second [free first,touch second,free second] &&
  check hidden [bind second hidden,free first,later second] &&
  !check hidden [free hidden,touch hidden,.trap]

-- resend
#guard check hidden [publish [first]] && check second [publish [first]] &&
  !check second [free second,publish [first]] &&
  !check hidden [free hidden,publish [first]]

end Practical.Memory.NestedChecks

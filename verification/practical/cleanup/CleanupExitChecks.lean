import CleanupCaseChecks

namespace Practical.Cleanup.ExitChecks
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Order Program Cases

def readLater := Code.register (Action.read first 0 1)
def doneEarly : Cmd := .jump .returning

-- order
#guard verify (seq [one first,later first,readLater,doneEarly,free first]) &&
  !verify (seq [one first,readLater,later first,doneEarly]) &&
  !verify (seq [one first,doneEarly,later first]) &&
  verify (seq [one first,.scope readLater,free first])

-- early
#guard verify (pair (seq [later first,publish [second],free second]) (arm first second false)) &&
  !verify (pair (seq [later first,publish [first]]) (arm first second false)) &&
  verify (seq [one first,later first,.scope (.scope doneEarly),free first]) &&
  !verify (seq [one first,later first,.scope (.scope (publish [first]))])

-- stop
#guard verify (seq [one first,.switch 5 (seq [later first,.jump (.stop 5),free first])]) &&
  !verify (seq [one first,.switch 5 (.jump (.stop 5))]) &&
  !verify (.jump (.stop 5)) && !verify (.jump (.again 4)) &&
  !verify (.flag 0 true .skip .skip)

def cycle (post : Cmd) (label := 7) : Cmd :=
  seq [.action (.mark 0 false), .loop 7
    (.flag 0 true (.jump (.stop 7))
      (seq [one first,later first,.switch 1 (.jump (.again label)),free first]))
    (seq [post,.action (.mark 0 true)])]

-- post
#guard verify (cycle .skip) && !verify (cycle (touch first)) && !verify (cycle .skip 6) &&
  !verify (.loop 1 .skip .skip) false 16 &&
  verify (.loop 1 (seq [one first,later first,doneEarly]) (touch first))

-- trap
#guard verify .trap && verify (seq [one first,.trap,free second]) &&
  !verify (seq [one first,free first,touch first,.trap]) &&
  !verify (.choose .trap (one first)) &&
  verify (.choose .trap (seq [one first,free first])) &&
  !verify (seq [one first,.action (.read first 8 1),.trap])

def testInput (c : Cmd) :=
  let (w,h) := claim empty 2 0 (Program.payload 8)
  validates h (put {} first (issued w 2)) false 40 c

-- private
#guard testInput (touch first) && !testInput (free first) &&
  !testInput (seq [free first,.trap]) &&
  !testInput (seq [.action (.install dest first),.trap]) &&
  !testInput (seq [.action (.relocate first 16),.trap]) &&
  !testInput (seq [one second,.action (.attach first 0 second),.trap]) &&
  !testInput (publish [first]) &&
  testInput (seq [one second,.action (.attach second 0 first),free second])

end Practical.Cleanup.ExitChecks

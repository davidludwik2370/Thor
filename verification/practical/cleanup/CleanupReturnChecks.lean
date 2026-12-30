import CleanupCaseChecks
import CleanupWitness
import CleanupSelection

namespace Practical.Cleanup.ReturnChecks
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Order Program Cases

def replace := Code.register (Action.bind [some dest] [second])
def late (live : Bool) (drop : Place) :=
  seq [one first,one second,bind dest first,later drop,replace,publish [dest] live]

-- delayed
#guard verify (late true first) && !verify (late true second) &&
  verify (late false second) && !verify (late false first) &&
  verify (seq [one first,.register (.erase first), publish [first] false]) &&
  !verify (seq [one first,.register (.erase first), publish [first] true])

def link := Code.action (Action.attach first 0 second)
def tree (tail : Cmd) := seq [one first,one second,link,tail,publish [first]]

-- descendant
#guard verify (tree .skip) && verify (tree .skip) true &&
  !verify (tree (free second)) && !verify (tree (later second)) &&
  !verify (tree (.action (.install dest second))) &&
  !verify (tree (.action (.relocate second 16))) &&
  !verify (tree (.action (.relocate first 16))) &&
  !verify (tree (.action (.attach second 0 first)))

def displaced (cleanup : Cmd) :=
  tree (seq [one dest,.action (.attach first 0 dest),cleanup])

-- overwritten
#guard verify (displaced (free second)) && !verify (displaced .skip) &&
  !verify (displaced (free dest)) && verify (displaced (later second))

def duplicate := seq [one first, bind dest first,publish [dest,first]]
def repeatedChild := seq [one first,one second,link,publish [first,second]]

-- repeated
#guard verify duplicate true && !verify duplicate &&
  verify repeatedChild true && !verify repeatedChild &&
  !verify (seq [one first,later first,publish [first]]) true

-- Change only the certificate. A missing occurrence, wrong path, extra
-- caller cell or changed payload must fail independently of generation.
def corruptions :=
  let (w,h) := claim empty 2 0 (Program.payload 8)
  let v := issued w 2
  let s : Program.Store := {publish := .now [.allocation v]}
  let vs := [value (.allocation v)]
  match make false empty h s vs with
  | none => false
  | some c =>
    let accept := Publication.accepts empty h vs []
    accept c && !accept {c with links := []} &&
      !accept {c with links := c.links.map (fun (l : Publication.Link) => ⟨[0,1],l.sent⟩)} &&
      !accept {c with caller := (claim c.caller 2 0 (Program.payload 8)).2} &&
      !accept {c with results := [value (.scalar 11)]} &&
      !accept {c with caller := {h with shared := {h.shared with objects := [(w.base, Program.payload 9)]}}}

-- tampering
#guard corruptions

def lateStatus (namedSlot : Bool) :=
  seq [.action (.mark 0 true),.action (.mark 1 false),.register (.mark 0 false),
       .action (.output [.status 1,.status 0] namedSlot),.jump .returning]
def observed (mode : Bool) :=
  (Witness.run (plan empty false) (fun _ => 0) 96 (beginAt empty {} (lateStatus mode))).map
    (fun r => r.vs.map (·.bits))

-- status
#guard verify (lateStatus true) && verify (lateStatus false) &&
  observed true == some [[0],[0]] && observed false == some [[0],[1]] &&
  !verify (seq [one first,.register (.output [] false),free first,publish [] false]) &&
  !verify (seq [.action (.output [.status 3] true),.jump .returning])

end Practical.Cleanup.ReturnChecks

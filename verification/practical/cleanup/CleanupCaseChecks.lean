import CleanupEmit

namespace Practical.Cleanup.Cases
open PartC
open Production
open Production.Standard.General History Safety
set_option autoImplicit false
open Order Program Place
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

def empty : Heap := ⟨⟨[],[],[],[],[],[]⟩,1⟩
def verify (c : Cmd) (copy := false) (fuel := 96) := validates empty {} copy fuel c
def one (p : Place) := Code.action (Action.alloc p 2 8)
def free (p : Place) := Code.action (Action.release p none)
def later (p : Place) := Code.register (Action.release p none)
def touch (p : Place) := Code.action (Action.read p 0 1)
def bind (p q : Place) := Code.action (Action.bind [some p] [q])
def seq (cs : List Cmd) : Cmd := cs.foldr Code.thenDo .skip
def publish (ps : List Place) (mode := true) : Cmd :=
  .thenDo (.action (.output (ps.map Operand.place) mode)) (.jump .returning)
def first := Place.local 0
def second := Place.local 1
def dest := Place.local 2

-- Return the selected owner at one shared return. One path never
-- registers a defer. A deletion inside the other branch would be too late
-- if the association between the selected slot and the cleanup were lost.
def arm (p q : Place) (post : Bool) :=
  seq [bind dest p,if post then later q else free q]

def pair (x y : Cmd) :=
  seq [one first, one second, .choose x y, publish [dest]]

def shared := pair (arm first second true) (arm second first false)

theorem accepts : verify shared := by decide +kernel

theorem allExits : Safety.Checked Program.labels (fun q => q = beginAt empty {} shared)
    (Review.produces (plan empty false)) := Program.activation accepts

-- A wrong release, a missing continuation, a repeated release and a use
-- after cleanup must all fail even though the unmodified first arm passes.
def wrong := pair (arm first second true) (arm second second false)
def omitted := pair (arm first second true) (bind dest second)
def twice := pair (arm first second true) (seq [arm second first true,free first])
def stale := pair (arm first second true) (seq [arm second first false,touch first])

theorem rejects :
    ¬verify wrong ∧ ¬verify omitted ∧ ¬verify twice ∧ ¬verify stale ∧
    ¬verify shared false 4 := by decide +kernel

end Practical.Cleanup.Cases

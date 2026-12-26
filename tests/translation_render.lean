import ThorRenderBoundary

namespace RenderExamples
open ThorRenderPlan ThorRenderSteps
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

-- Blocking takes precedence over replacements, a terminal error cannot
-- fall through, and a declined handler may have changed compiler state.
def mark (key : String) (v : Nat) : Handler Nat Nat Nat :=
  fun label state => (state+1, if key == label then some (.error v) else none)

def exitWith (n : Nat) : Next Nat Nat Nat := fun s => (s,.ok n)

def result (r : Result Nat Nat Nat) : Nat × Bool × Nat :=
  match r with
  | (s,.ok x) => (s,true,x)
  | (s,.error e) => (s,false,e)

example : result (dispatch true "Call" "" true (fun _ => false)
    (mark "blocked" 42) (exitWith 99) 2) = (5,false,42) := by decide +kernel
example : result (dispatch true "Runtime" "" true (fun _ => false)
    (mark "runtime" 0) (exitWith 5) 7) = (8,false,0) := by decide +kernel

example : candidates typed "Assignment" "**=" true true = ["set"] := by decide +kernel
example : candidates typed "Assignment" "**=" true false =
    ["struct_math","big","power_assignment","temporary","switch_binding","write","set"] :=
  by decide +kernel
example : candidates typed "Binary" "**" false false =
    ["struct_math","big","set","power"] := by decide +kernel
example : candidates typed "Call" "" true false =
    ["struct_math","big","temporary","default_call","extrema","checked_call","set","grouping"] :=
  by decide +kernel

-- The classifier observes state *after* declining all early probes.
def protect (s : Nat) := s == (candidates early "Assignment" "**=" true false).length
example : (result (dispatch true "Assignment" "**=" true protect
    (mark "power_assignment" 18) (exitWith 55) 0)).2 = (true,55) := by decide +kernel

-- Re-enter on the same packet with a different operator. A nested failure
-- cannot be replaced by an outer success.
def tags : Bool → String × String × Bool
  | true => ("Index","",true)
  | false => ("Call","",true)

def descend (child : Render Bool Nat Nat Nat) (i : Bool) : Handler Nat Nat Nat :=
  fun key s =>
    if !i && key == "default_call" then
      let (u,a) := child true (s+1)
      (u,some a)
    else if key == "access" then (s+1,some (.error 7)) else (s,none)

def test := nested true tags (fun _ _ => false) descend (fun _ _ => exitWith 9)
  (fun _ => exitWith 0)
example : result (test 1 false 4) = (5,true,0) := by decide +kernel
example : result (test 2 false 4) = (6,false,7) := by decide +kernel

open ThorRenderBindings
def captures : List Capture := [(1,"x"),(3,"z"),(1,"y")]
def outer : ThorRenderBindings.Map := fun i => if i == 1 then some ["outer"] else none
example : (install captures outer).1 1 = some ["outer","x","y"] := by decide +kernel
example : restore (install captures outer).2 (install captures outer).1 1 = some ["outer"] :=
  by decide +kernel
example : restore (install captures outer).2.reverse (install captures outer).1 1 ≠ outer 1 :=
  by decide +kernel
example : captureAt [1,0,2,1] (fun (i,j) => some (10*i+j)) 2 "p_" 5 =
  some (21,"p_scope_allocator_5") := by decide +kernel
example : captureAt [1,0,2,1] (fun _ => some 0) 4 "p_" 5 = none := by decide +kernel

open ThorHelperEffects
def drain (s : Step Nat Nat) := [fun n => n*10+1,fun n => n*10+2].reverse.foldl
  (fun r f => close f r) s
example : drain (.ok 0 42) = .ok 21 42 := by decide +kernel
example : drain (.leave 7 0) = .leave 7 21 := by decide +kernel
example : drain (.diverge 6) = .diverge 6 := by decide +kernel

open ThorRenderHost
def atSite : ThorTyped.Site := ⟨0,3,9⟩
def snapshot : ThorStageSnapshot.Frozen :=
  ⟨.atom "u8" false,.ref ⟨.slice,1,1,1,false⟩ (.raw 1),[8]⟩
def hit : ThorTyped.Site × ThorStageExecute.Result := (atSite,.ready (.constructor snapshot))
def stopHere : ThorTyped.Site × ThorStageExecute.Result := (atSite,.pending)
example : (consume true [hit,hit] []).2.length = 2 := by decide +kernel
example : (consume true [hit,stopHere,hit] []).1.map Prod.fst = [atSite,atSite] := by decide +kernel
example : (consume true [hit,stopHere,hit] []).2.length = 1 := by decide +kernel
example : (consume true [(atSite,.error atSite .malformed),hit] []).2 = [] := by decide +kernel
example : (consume true [(atSite,.residual),hit] []).1.map (·.2.2) = [none,some snapshot] :=
  by decide +kernel
example : prepared (.ready (.constructor {snapshot with data := []})) = false := by decide +kernel

end RenderExamples

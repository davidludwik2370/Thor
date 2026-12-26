import ThorCompose

namespace Trace
open ThorSemantics ThorCompose

def emit (n : Nat) : Plan Unit := .shared (mark n)
def event (n : Nat) (x : α) : Plan α := .letIn (emit n) fun _ => .shared (done x)

def dispatchSlot (i bound : Nat) : Plan Unit :=
  let bounds := fun k => event k (Int.ofNat (if k == 3 then bound else bound+1))
  let which := Plan.chooseArm (event 2 (Int.ofNat i)) bounds [(.lt,3,4),(.lt,5,6)] 0
  let arms := fun k => if k == 0 then none else some (event k ([if k == 4 then 1 else 2] : Values))
  switchStore (event 1 0) which arms (fun j vs => .shared (assign j .integer (.num (vs.headD 0))))

def trial (bound jump whenValue : Nat) : Plan Unit :=
  let inner := fun i j =>
    Plan.deferDo
      (.letIn (.shared (assign 0 .integer (.num 0))) fun _ =>
       .letIn (dispatchSlot i bound) fun _ =>
       .letIn (.shared (ThorCore.integer 0)) fun v =>
       .letIn (emit (20 + v.toNat)) fun _ =>
       if v.toNat != whenValue || j != 0 then .shared (done ()) else
       match jump with
       | 1 => .shared (stop (.cont 1))
       | 2 => .shared (stop (.brk 1))
       | 3 => .tail (.shared (done []))
       | _ => .shared (done ()))
      (emit 8)
  let outer := Plan.each 1 8 (.shared (done 3)) fun i =>
    .deferDo (.each 2 8 (.shared (done 2)) (inner i)) (emit 9)
  .deferDo (.letIn outer fun _ => emit 7) (emit 10)

def observe (dst : Bool) (p : Plan Unit) :=
  match p.run dst {} with
  | (.ok (),s) | (.error (.returned []),s) => s.trace
  | _ => []

def traces (dst : Bool) :=
  (List.range 4).flatMap fun b => (List.range 4).flatMap fun j =>
    (List.range 3).map fun k => observe dst (trial b j k)

#eval IO.println (traces false)
#eval IO.println (traces true)
end Trace

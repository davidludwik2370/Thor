import P3GeneralDeterminism

/- Compositions of resolved terms. The trace of the nested case is
   also exercised by fixtures/return-capture. This is an instance of
   the general semantics, not a parser correspondence claim. -/
namespace Production.Standard.General.Control.Cases
open PartC
set_option autoImplicit false
set_option maxHeartbeats 50000000
set_option maxRecDepth 50000

abbrev W := BitVec 64
abbrev Code := Term W
def site (i : Nat) : Site := ("block.thor",i,i+1)
def key (i : Nat) : Callee := (site i,[])
def trace (xs : List W) := xs.map Blocks.newline
def emit (v : W) : Code := .action (.advance (site 20) (Blocks.newline v) skip)
def mark (v : W) := sequence (emit v) (values [v])
def one (vs : List W) (next : W → Code) : Code :=
  match vs with
  | [v] => next v
  | _ => .action (.stop (.failed "expected one value"))
def get (w : Window) (k : W → Code) : Code :=
  .action (.load (site 30) w 0 8 "int" (fun v => k (Pilot.decode v)))
def set (w : Window) (x : W) : Code :=
  .action (.store (site 31) w 0 (Pilot.encode x) skip)
def inc (w : Window) (x : W) := get w (fun old => set w (old+x))
def localCell (slot : Nat) (body : Window → Code) : Code :=
  .action (.allocate (site 32) slot 0 (Pilot.encode 0) fun w =>
    .ensure (body w) (fun _ => .action (.release (site 33) w skip)))

def result (w : Window) (v : W) (useBare : Bool) : Code :=
  if useBare then
    .bind (mark v) fun vs => one vs fun x => sequence (set w x)
      (bare (site 40) (get w (fun y => values [y])))
  else saveResults (site 40) (fun vs => one vs (set w)) [mark v]

def iteration (w : Window) (useBare : Bool) (i : W) : Code :=
  .ensure
    (if i == 0 then .finish (.again (site 51) (site 50)) else
      switchOn (site 60) (· == [1]) (mark i) (fun vs =>
        [⟨none,result w 99 useBare⟩,
         ⟨some (values [if vs == [1] then 1 else 0]),
            sequence (emit 11) (.finish (.fall (site 61) (site 60)))⟩,
         ⟨some (values [if vs == [2] then 1 else 0]),result w 3 useBare⟩]) skip)
    (fun _ => emit (20+i))

def work (useBare : Bool) (n : W) (serial : Nat) : Code :=
  localCell (2*serial) fun answer => localCell (2*serial+1) fun cursor =>
    block (fun _ => result answer 8 useBare)
      [.later (fun _ _ => get answer emit),
       .later (fun _ _ => inc answer 100),
       .execute (fun _ => whileDo (site 50) (· == [1])
         (get cursor (fun i => values [if i.slt n then 1 else 0]))
         (get cursor (iteration answer useBare)) (inc cursor 1))] ()

def run (n : W) : Code :=
  .bind (invokeAt (key 1) (site 10) [values [n]]) (fun resultList => one resultList emit)

def project (useBare : Bool) (body : Code) : Project W where
  pointerBytes := 8
  positive := by decide
  table k := if k = key 1 then some (fun _ vs n => one vs (fun arg => work useBare arg n)) else none
  entry _ := some body
  encode := List.map Pilot.encode

def root (b : Bool) (body : Code) : Flow.Config (project b body).machine :=
  config (project b body) (Authority.enter Literal.initial []) body [] 0
def main : Code := sequence (run 3) (run 0)
def answer : Flow.Answer := ⟨trace [20,1,11,3,21,103,3,8,108,8],.returned [],Literal.initial⟩

theorem snapshots (b : Bool) :
    Flow.finish 220 (root b main) = some answer ∧ linear (project b main) 220 (root b main) := by
  cases b <;> decide +kernel

theorem allInputs (b : Bool) : Vetting.Safe (Flow.memory (project b main).machine) :=
  closed (p := project b main) (q := root b main) (fun _ _ => rfl)
    (snapshots b).2 (snapshots b).1

theorem traceIncluded (b : Bool) :
    Observed (Flow.motion (project b main).machine) (root b main)
      (.finite answer.output answer.result answer.shared) :=
  Flow.observed (snapshots b).1

-- Observe the actual control machine, including structured unwinding.
private def during (d : W) (body : Code) : Code := sequence (.onFinish (emit d)) body
private def observedTemps (body : Code) (xs : List W) : Bool :=
  Flow.finish 100 (root false body) == some ⟨trace xs,.returned [],Literal.initial⟩
#guard observedTemps (.expression (during 3 (during 2 (emit 1)))) [1,2,3]
#guard observedTemps (.expression (during 4 (sequence
  (.expression (during 2 (emit 1))) (emit 3)))) [1,2,3,4]
#guard observedTemps (.ensure (.expression (during 2 (sequence (emit 1)
  (.finish (.ret (site 4) []))))) (fun _ => emit 3)) [1,2,3]
#guard observedTemps (.expression (branch (· == [1]) (values [0])
  (during 3 (emit 2)) (emit 1))) [1]
#guard (postpone (emit 1) [.caller,.temporary []]).isNone

end Production.Standard.General.Control.Cases

import OwnWitness

/- Executable observations only. Python reconstructs these independently
   from sets of concrete paths. None of this output is used to prove a lemma. -/
namespace Practical.Own.Grid
open Witness Life
set_option autoImplicit false

def states : List Path := Id.run do
  let mut result := []
  for a in [absent,live,dead] do
    for b in [absent,live,dead] do
      let p : Path := ⟨fun o => if o == 0 then a else b, none, false⟩
      result := p :: result
      for o in [0,1] do
        if p.life o != absent then
          for v in [false,true] do
            result := {p with chosen := some o,view := v} :: result
  return result.reverse

def bits (xs : List Bool) := String.ofList (xs.map (fun t => if t then '1' else '0'))

def observe (f : Facts) := bits (f.view :: [0,1].flatMap (fun o =>
  [f.life o absent, f.life o live, f.life o dead, f.refs o, f.conditional o,
   f.permits o, f.whole o, f.stamped o, (Facts.kill o f).permits o]))

def arms : List Path := [0,1].flatMap fun keep => [false,true].flatMap fun tail =>
  [false,true].map fun other => arm keep (if other then 1 - keep else keep) tail

-- Same domain as the native State::join regression. Include both copies
-- captured before release and the header after another control-flow join.
def native : List Facts := (List.range 8).map fun mask =>
  snapshot ⟨fun o => if mask.testBit (o+1) then live else dead, some (mask % 2), false⟩

def resultCase (kept drop : Nat) : Facts :=
  let both : Path := ⟨fun _ => live,some kept,false⟩
  let x := snapshot both
  let (now,stack) := match drop with
    | 0 => (x,[])
    | 1 | 2 => (Facts.kill (drop-1) x,[])
    | _ => (x,[drop-3])
  (unwind Facts.kill ⟨⟨.ret,0,[],now⟩,stack⟩).state

def lines : IO Unit := do
  for a in states do
    for b in states do
      IO.println ("pair " ++ observe (union (snapshot a) (snapshot b)))
  for a in arms do
    for b in arms do
      let merged := union (snapshot a) (snapshot b)
      for c in arms do
        let group := Slots.add union apart (.two (snapshot a) (snapshot b)) (snapshot c)
        IO.println ("triple " ++ observe (union merged (snapshot c)) ++ bits [pairOk group])
  -- Direct/argument/generic/selected callbacks and cleanup modes project
  -- to the same header-read test. Compare both early and joined results.
  for a in arms do
    for b in arms do
      IO.println ("read " ++ bits [acceptsBoth (snapshot a),acceptsBoth (snapshot b),
        acceptsBoth (union (snapshot a) (snapshot b))])
  for a in [0,1] do
    for i in [:5] do
      for b in [0,1] do
        for j in [:5] do
          let x := resultCase a i
          let y := resultCase b j
          IO.println ("return " ++ bits [x.whole a, y.whole b, x.life (1-a) live, y.life (1-b) live])
  for a in native do
    for b in native do
      for o in [0,1] do
        let captured := union a b
        let later := Facts.kill o captured
        for c in native do
          IO.println ("release " ++ bits [acceptsBoth captured, acceptsBoth later,
            acceptsBoth (union later c)])

end Practical.Own.Grid

def main : IO Unit := Practical.Own.Grid.lines

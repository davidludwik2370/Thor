import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.BufferTraceCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

-- Ignore the release of local frame storage. Inspect the byte sizes
-- of distinct default allocations so swapping their order is visible.
-- A failed access, a surviving allocation and an exhausted witness are
-- all different outcomes.
inductive Outcome where
  | clean
  | left (objects : Nat)
  | fault (kind : String)
  | trapped (msg : String) (objects : Nat)
  deriving DecidableEq

def inspectWhere {m : Flow.Machine} (keep : Value → Bool) : Nat → Flow.Config m → Option (List Nat × Outcome)
  | 0,_ => none
  | fuel+1,q =>
    let alive := q.1.shared.objects.filter (fun (_,v) => keep v)
    match Flow.first q with
    | .inl (.returned []) =>
      some ([],if q.1.shared.objects.isEmpty then .clean else .left alive.length)
    | .inl (.trapped _ msg) => some ([],.trapped msg alive.length)
    | .inl _ => none
    | .inr e => do
      unless Flow.passes q.1 e.access do
        return ([],.fault (match e.access with
          | some (.read ..) => "read"
          | some (.write ..) => "write"
          | some (.release _) => "release"
          | _ => "other"))
      let (tail,stop) ← inspectWhere keep fuel e.after
      if let some (.release w) := e.access then
        if (alive.lookup w.base).isSome then return (w.size::tail,stop)
      return (tail,stop)

def inspect {m : Flow.Machine} := @inspectWhere m (fun v => v.ty == "int-array")

def trace (body : String) (source := "") (action := "run") (flags : List String := []) := do
  let .executable r := (← Jobs.sample (Optionals.sample source body action flags)).leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  inspect 900 q

#guard trace "a~:=make([]int,1);b~:=make([]int,3)" == some ([24,8],.clean)
#guard trace "a~,b~:=make([]int,3),make([]int,1)" == some ([8,24],.clean)
#guard trace "a~,b~:=both()" "both::proc()->([]int,[]int){return make([]int,1),make([]int,3)}" ==
  some ([24,8],.clean)
#guard trace "a~:=make([]int,1);b:=make([]int,3);defer delete(b);c~:>make([]int,4);return" ==
  some ([32,24,8],.clean)
#guard trace "a~:=make([]int,1);{b~:=make([]int,3)};c~:=make([]int,4)" ==
  some ([24,32,8],.clean)
#guard trace "for i in 1..<5 {a~:=make([]int,i);if i<3 {continue};break}" ==
  some ([8,16,24],.clean)
#guard trace "a~:=make([]int,0);b~:=make([]u8,3)" == some ([3],.clean)
#guard trace "a:=make([]int,1);defer delete(a);delete(a);a=make([]int,5)" ==
  some ([8,40],.clean)
#guard trace "a~:=make([]int,2);i:=3;x:=a[i]" == some ([],.trapped "bounds" 1)
#guard trace "i:=-1;a:=make([]int,i);delete(a)" == some ([],.trapped "Invalid slice length for make" 0)
#guard trace "a:=make([]int,2)" == some ([],.left 1)
#guard trace "a:=make([]int,2);a=make([]int,3);delete(a)" == some ([24],.left 1)
#guard trace "a:=make([]int,2);v:=a[:];delete(a);n:=len(v)" == some ([16],.clean)
#guard trace "a:=make([]int,2);v:=a[:];delete(a);n:=v[0]" == some ([16],.fault "read")
#guard trace "a:=make([]int,2);v:=a;delete(a);v[1]=7" == some ([16],.fault "write")
#guard trace "a:=make([]int,2);v:=a;delete(a);delete(v)" == some ([16],.fault "release")
#guard trace "a:=make([]int,2);v:=a[:];delete(v)" == some ([],.fault "release")
#guard trace "a:=make([]int,2);v:=a[:0];delete(v)" == some ([],.fault "release")
#guard trace "a:=make([]int,2);defer a[1]=3;defer delete(a)" == some ([16],.fault "write")
#guard trace "a:=make([]int,2);defer delete(a);defer a[1]=3" == some ([16],.clean)
#guard trace "a:=make([]int,2);v:=a;delete(a);a=make([]int,2);x:=v[0]" == some ([16],.fault "read")
#guard trace "a:=make([]int,2);w:=a[:];delete(a);b:=[1,2];copy(b[:],w)" == some ([16],.fault "read")
#guard trace "a~:=make([]int,3)" "" "build" ["-disable-assert"] == some ([24],.clean)
#guard trace "a~:=make([]int,3)" "" "run" ["-disable-assert","-no-bounds-check","-o:speed"] == some ([24],.clean)
#guard trace "a~:=make([]int,3)" "" "vet" == some ([24],.clean)

end Production.Standard.General.Source.Raw.Tests.BufferTraceCases

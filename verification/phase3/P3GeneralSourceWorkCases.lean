import P3GeneralSourceWorkReview
import P3GeneralSourceFormatCases

namespace Production.Standard.General.Source.Raw.Tests.WorkCases
open PartC RequestTests Process Request Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

def uses := "import w \"thor:workers\""
def update := "bump::proc(xs:[]int){for i in 0..<len(xs){xs[i]+=1}}"
def inspect := "see::proc(xs:[]int){_=xs[0]}"
def plain := "j:=w.write(xs,bump);w.wait(j)"

def client (body : String) (helpers := update) (imports := uses) (cmd := "run")
    (actual := "/src/runtime/workers") := do
  let extra := helpers ++ "\nsample::proc(xs:[]int){" ++ body ++ "}"
  let x := FormatCases.sample "" imports cmd extra
  let base := Physical.effective x
  let w : ThorShipReads.World := fun
    | .binding "/src/runtime/workers" => some (.resolved actual)
    | q => base q
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  let j := Requests.key (Reviewed.canonical i)
  let img ← config host j
  let fs ← parse {img with disk := j.entries} j.entries
  let s ← Service.client w (Packages.context host j) fs [.workers]
  let a := Question.answers (← Question.solve s)
  let p ← lookup (some s) "/p/main.thor" "sample" none a
  Work.procedure s a j.command p

def start (body : String) (n : Nat) (helpers := update) (imports := uses) (cmd := "run") := do
  let ⟨c,code⟩ ← client body helpers imports cmd
  let [param] := c.head.inputs | none
  let (w,h) := claim ⟨Literal.initial,1⟩ 33 0 ⟨"int-array",List.replicate (8*n) 0,[]⟩
  let env : Work.Locals := ⟨c.head.key.1,
    [(slot (param.binder,c.head.key.2) false 0,.data (.view w))],0,[]⟩
  let p := Work.scope (fun _ => .done) code env []
  return (w.base,h,({todo := p,serial := 1} : Work.Team))

-- Only the example explorer has a step count. There is no tick bound
-- in Work.machine. Check permissions at every instruction.
abbrev Policy := Work.Team → Nat
abbrev Observed := List Nat × Nat × Nat

def schedule (dispatch : Nat) : Policy := fun s =>
  match s.todo with
  | .dispatch .. => dispatch*(s.remote.length+1)
  | _ => 0

def witness (key : Ref) (n : Nat) (coin : Policy) :
    Nat → Work.Team → Heap → Nat → Option (Except String Observed)
  | 0,_,_,_ => none
  | fuel+1,s,h,calls =>
    let m := Work.machine .done
    let i := Work.step s (coin s)
    match Flow.perform m h i with
    | .inl (.returned []) => do
      let v ← h.shared.objects.lookup key
      let values := (List.range n).map fun k => (Pilot.decode (bytesAt 8 v (k*8) 8 "int")).toNat
      return .ok (values,calls,← h.shared.owners.lookup key)
    | .inl (.trapped _ msg) => some (.error msg)
    | .inl _ => none
    | .inr e =>
      if Flow.passes h e.access then
        let count := match i with | .indirect .. => calls+1 | _ => calls
        witness key n coin fuel e.after.2 e.after.1 count
      else none

def execute (body : String) (n := 4) (coin := schedule 0) (helpers := update)
    (imports := uses) (cmd := "run") := do
  let (r,h,state) ← start body n helpers imports cmd
  witness r n coin 1800 state h 0

def values (body : String) (n := 4) (coin := schedule 0) (helpers := update)
    (imports := uses) (cmd := "run") := do
  let .ok res ← execute body n coin helpers imports cmd | none
  return res

def failure (body : String) (coin := schedule 0) := do
  let .error err ← execute body 4 coin | none
  return err

#guard (client plain).isSome
#guard values plain == some ([1,1,1,1],1,0)

def joined := "j:=w.spawn(xs,bump);copy:>j;ys:=w.join(copy);q:=w.write(ys,bump);w.wait(q)"
def late := "j:>w.write(xs,bump);k:=j;defer w.wait(j=k);return"
def split (cut : String) := "j:=w.split_write(xs," ++ cut ++ ",bump);w.wait(j)"
def partition (n : String) := "w.partition(xs," ++ n ++ ",bump)"
def spans := "a:=w.write_range(xs,0,2,bump);b:=w.write_range(xs,2,4,bump);w.wait(b);w.wait(a)"
def reader := "a:=w.read(xs,see);b:=w.read(xs,see);w.wait(a);w.wait(b)"
def swap := "j:=w.write(action=bump,xs=xs);w.wait(j=j)"
def started := "j:=w.write(xs,bump);"
def readOne := "j:=w.read(xs,bump);w.wait(j)"

-- Scheduling does not change the number of calls, the identity of the
-- allocation or which slots of a disjoint payload are modified.
#guard values swap 4 (schedule 1) == some ([1,1,1,1],1,0)
#guard values joined == some ([2,2,2,2],2,2)
#guard values late == some ([1,1,1,1],1,0)
#guard values spans == some ([1,1,1,1],2,0)
#guard values spans 4 (fun t => t.remote.length) == some ([1,1,1,1],2,0)
#guard values reader 4 (schedule 1) inspect == some ([0,0,0,0],2,0)
#guard values (split "0") == some ([1,1,1,1],2,0)
#guard values (split "4") 4 (schedule 1) == some ([1,1,1,1],2,0)
#guard values (split "2") 4 (fun t => t.remote.length) == some ([1,1,1,1],2,0)
#guard values (partition "3") 5 == some ([1,1,1,1,1],3,0)
#guard values (partition "8") 2 == some ([1,1],2,0)
#guard values (partition "1") 3 (schedule 2) == some ([1,1,1],1,0)
#guard values (partition "3") 0 == some ([],0,0)

-- Explicit checks precede unsigned conversion, even for empty input.
#guard failure (split "-1") == some "workers.split_write cut outside slice"
#guard failure (split "5") == some "workers.split_write cut outside slice"
#guard failure (partition "0") == some "workers.partition needs a positive count"
#guard failure (partition "-1") == some "workers.partition needs a positive count"
#guard failure (spans.replace "0,2" "2,1") == some "workers.write_range outside slice"
#guard failure (spans.replace "2,4" "2,7") == some "workers.write_range outside slice"
#guard failure plain (schedule 2) == some "cannot allocate a worker"
#guard failure (partition "2") (fun _ => 1) == some "cannot allocate worker jobs"

-- An unresolved binding or unsupported obligation is never a normal return.
#guard (client plain update uses "run" "/elsewhere").isNone
#guard (client (plain.replace "w.write" "w.wait")).isNone
#guard (client (plain.replace "w.wait" "w.join")).isNone
#guard (client (plain.replace "w.write" "w.spawn")).isNone
#guard (client (plain.replace "w.write" "w.read")).isNone
#guard (client plain "bump::proc(v:int){}").isNone
#guard (client plain "bump::proc(xs:[]int)->int{return 1}").isNone
#guard (client plain "bump::proc(xs:[]int){delete(xs)}").isNone
-- The same input contract applies to a callback read job even if the
-- callback never happens to write through its required capability.
def demandsWrite := "bump::proc(#mut xs:[]int){_=xs[0]}"
#guard (client readOne demandsWrite).isNone
#guard (client plain demandsWrite).isSome
#guard (client readOne (demandsWrite.replace "#mut" "#ro")).isSome
#guard (client readOne (demandsWrite.replace "bump" "other" ++
  "\nbump::proc(xs:[]int){other(xs)}")).isNone
#guard (client readOne "bump::proc(xs:[]int){ys:=xs[:];ys[0]=1}").isNone
#guard (client readOne (update.replace "bump" "change" ++ "\nbump::proc(xs:[]int){change(xs)}")).isNone
#guard (client (spans.replace "2,4" "len(xs),4")).isNone
#guard (client (swap.replace "xs=xs" "action=bump")).isNone
#guard (client ("w:=0;" ++ plain)).isNone
#guard (client ("bump:=0;" ++ plain)).isNone
#guard (execute started).isNone
#guard (execute (started ++ "k:=j;w.wait(j);w.wait(k)")).isNone
#guard (execute (late.replace "return" "w.wait(k)")).isNone
#guard (execute (joined.replace "w.write(ys" "w.write(xs")).isNone
#guard (execute (spans.replace "2,4" "1,4")).isNone
#guard (execute (spans.replace "2,4" "1,4") 4 (schedule 1)).isNone
#guard (execute (spans.replace "2,4" "1,4") 4 (fun t => t.remote.length)).isNone
#guard values (spans.replace "2,4" "1,1") == some ([1,1,0,0],2,0)


def nested := "change::proc(xs:[]int){xs[0]+=3}\nbump::proc(xs:[]int){change(xs);defer change(xs)}"
def suffix := "a:=w.write(xs[1:],bump);w.wait(a)"
def mixed := "a:=w.write_range(xs,0,1,bump);b:=w.write(xs[1:],bump);w.wait(b);w.wait(a)"
def again := "j:=w.spawn(xs,bump);a:=w.join(j);k:=w.spawn(a,bump);b:=w.join(k)"
def selected := "import _ \"thor:workers\" / write, wait"
def dataFirst := "write(xs=xs,action=bump)"
def viaHelper := update ++ "\ncut::proc()->int{return 2}"

#guard values plain 4 (schedule 0) update uses "build" == some ([1,1,1,1],1,0)
#guard values plain 4 (schedule 0) update uses "vet" == some ([1,1,1,1],1,0)
#guard values ("j:=" ++ dataFirst ++ ";wait(j)") 2 (schedule 0) update selected == some ([1,1],1,0)
#guard values plain 3 (schedule 0) nested == some ([6,0,0],1,0)
#guard values suffix 3 == some ([0,1,1],1,0)
#guard values (split "cut()") 4 (schedule 0) viaHelper == some ([1,1,1,1],2,0)
#guard values again 2 (schedule 1) == some ([2,2],2,4)
#guard values (plain ++ ";" ++ suffix) 3 == some ([1,2,2],2,0)
#guard values ("when true {" ++ plain ++ "} else {missing()}") 2 == some ([1,1],1,0)
#guard (execute (again.replace "w.spawn(a" "w.spawn(xs")).isNone
#guard (execute (joined.replace "w.join(copy)" "w.join(copy);q2:=w.join(j)")).isNone
#guard (execute mixed).isNone
#guard (execute ("b:=w.write(xs[1:],bump);a:=w.write_range(xs,0,1,bump);w.wait(b);w.wait(a)")).isNone
#guard (execute (started ++ "k:=w.read(xs,see);w.wait(k);w.wait(j)") 4 (schedule 0)
  (update ++ "\n" ++ inspect)).isNone
#guard (execute (started ++ "k:=w.write(xs,bump);w.wait(k);w.wait(j)") 4 (schedule 1)).isNone
#guard (execute (spans.replace "xs,0,2" "xs[:],0,2")).isNone
#guard (execute (plain.replace "w.write" "w.spawn")).isNone

def ranges : List Workers.Span :=
  (List.range 4).flatMap fun lo => (List.range (4-lo)).map fun k => ⟨lo,lo+k⟩
#guard ranges.length == 10
#guard ranges.all fun a => ranges.all fun b =>
  let common := (List.range 3).any fun i => a.lo ≤ i && i < a.hi && b.lo ≤ i && i < b.hi
  Workers.Mode.compatible (.part a) (.part b) == !common

def path (id : Nat) : VetWorkers.Path := ⟨id,true,true⟩
def conflicts : Option Bool := do
  let q ← Work.registerJob {} .read [path 4,path 4] .remote
  let p ← Work.registerJob q .read [path 4] .inlineHere
  guard (Work.parent p 4 false && !Work.parent p 4 true)
  let r ← Work.finish p 0 false
  guard (!Work.parent r 4 true && (Work.finish r 0 false).isNone)
  let free ← Work.finish r 1 false
  let both ← Work.registerJob free .move [path 4,path 1] .inlineHere
  guard (!Work.parent both 4 false && !Work.parent both 1 false && (Work.finish both 2 false).isNone)
  let closed ← Work.finish both 2 true
  guard (Work.done closed && Work.parent closed 4 true && Work.parent closed 1 true)
  let empty ← Work.registerJob closed .read [] .inlineHere
  guard (!Work.done empty)
  return Work.done (← Work.finish empty 3 false)
#guard conflicts == some true
#guard (Work.registerJob {} .write [path 3,path 3] .remote).isNone
#guard (Work.registerJob {} .move [⟨0,true,false⟩] .remote).isNone
#guard (Work.registerJob {} .read [⟨0,false,true⟩] .inlineHere).isNone
#guard (Work.registerJob {} (.part ⟨0,3⟩) [path 2,path 1] .remote).isNone
#guard (Work.registerJob {} .read [path 0] .unavailable).isNone


end Production.Standard.General.Source.Raw.Tests.WorkCases

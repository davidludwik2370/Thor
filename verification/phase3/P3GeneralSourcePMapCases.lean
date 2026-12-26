import P3GeneralSourcePMapTeam
import P3GeneralSourceServiceFixture

namespace Production.Standard.General.Source.Raw.Tests.PMapCases
open PartC Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 28000000

def uses := "import b \"thor:basic\""
def twice := "twice::proc(x:int)->int{return x*2}"
def plain := "r:=b.pmap(xs,twice,workers=2)"
abbrev Call := Σ c : Body.Context, ParallelMap.Request c

def read (src : String) (extra := twice) (job := "int") (imports := uses)
    (cmd := "run") (l := Service.Library.basic) (actual := "/src/runtime/basic") :
    Option Call := do
  let defn := extra ++ "\nsample::proc(xs:[]" ++ job ++ "){" ++ src ++ "}"
  let (c,env,t) ← serviceCall defn imports cmd l actual
  return ⟨c,← ParallelMap.request c env t⟩

def room (n : Nat) (workers := 2) : ParallelMap.Resources :=
  ⟨workers,true,false,⟨n,false⟩,⟨64,⟨workers,false⟩⟩,⟨256,⟨workers-1,false⟩⟩,fun _ => true⟩

structure Seen where
  calls : Nat := 0
  writes : List Nat := []
  team : Nat × Nat := (0,0)
  returned : List Nat := []
  destinations : Nat := 0
  deriving DecidableEq

def observe (h : Heap) (xs : List Item) (state : Seen) : Option Seen := do
  match xs with
  | [] => return state
  | [.data (.view w)] =>
    if w.size == 0 then return state
    let (v,j) ← readable h w 0 w.size
    let ys := (List.range (w.size/8)).map fun i =>
      (Pilot.decode (bytesAt 8 v (j+i*8) 8 "int")).toNat
    return {state with returned := ys}
  | _ => none

def drive {c : Body.Context} (r : ParallelMap.Request c) (io : ParallelMap.Resources)
    (choose : Nat → Nat) : Nat → ParallelMap.State → Heap → Seen → Option (Except String Seen)
  | 0,_,_,_ => none
  | fuel+1,s,h,seen => do
    if let .joined vs := s.todo then return .ok (← observe h vs seen)
    let instr := ParallelMap.step r io s (choose fuel)
    let seen := match s.todo with
      | .busy q => {seen with team :=
          (max seen.team.1 q.caller.length,max seen.team.2 q.remote.length)}
      | _ => seen
    let after := match instr with
      | .allocate p .. => if p == r.site then {seen with destinations := seen.destinations+1} else seen
      | .indirect .. => {seen with calls := seen.calls+1}
      | .store p _ i _ _ => if p == r.site then {seen with writes := seen.writes ++ [i]} else seen
      | _ => seen
    match Flow.perform (ParallelMap.machine r io) h instr with
    | .inl (.trapped _ msg) => return .error msg
    | .inl _ => none
    | .inr e =>
      guard (Flow.passes h e.access)
      drive r io choose fuel e.after.2 e.after.1 after

def inputs := [1,2,3,4,5]

def execute (code : Option Call) (xs := inputs) (io := room 5) (coin := fun _ : Nat => 0) :
    Option (Except String Seen) := do
  let ⟨c,r⟩ ← code
  let [param] := c.head.inputs | none
  let bytes := xs.flatMap fun n => (Pilot.encode (BitVec.ofNat 64 n)).bits
  let (w,h) := claim ⟨Literal.initial,1⟩ 12 0 ⟨"jobs",bytes,[]⟩
  let env : Equations.Layout.Activation Item := ⟨c.head.key.1,
    [(slot (param.binder,c.head.key.2) false 0,.data (.view w))],0,[]⟩
  drive r io coin 3600 ⟨.operands (ParallelMap.arguments r env),1⟩ h {}

def ok (x : Option (Except String Seen)) (p : Seen → Bool) : Bool :=
  x.any fun y => y.toOption.any p

def result (a : Seen) := a.calls == 5 && a.destinations == 1 && a.returned == [2,4,6,8,10]

#guard (read plain).isSome
#guard ok (execute (read plain)) result

-- Remote first, caller first and alternating scheduling must agree on
-- stored positions. The first two schedules have different write traces.
def serial := [0,8,16,24,32]
#guard ok (execute (read plain)) fun x =>
  result x && x.team == (1,1) && x.writes == [24,32,0,8,16]
#guard ok (execute (read plain) inputs (room 5) (fun _ => 1)) fun x =>
  result x && x.team == (1,1) && x.writes == serial
#guard ok (execute (read plain) inputs (room 5) id) result
#guard ok (execute (read "r:=b.pmap(calculate=twice,workers=2,jobs=xs)")) result
#guard (read "r:=b.pmap(calculate=twice,workers=2,jobs=xs)").any fun v =>
  v.2.written.map Prod.fst == [1,2,0]
#guard ok (execute (read "r:=b.pmap(xs,twice)" twice "int" uses "build")) result
#guard ok (execute (read "r:=pmap(xs,twice)" twice "int" "import _ \"thor:basic\" / pmap" "vet")) result
#guard ok (execute (read "r:=m.pmap(xs,twice)" twice "int" "import m \"thor:parallel\""
  "run" .parallel "/src/runtime/parallel")) result
#guard (read plain twice "int" uses "run" .basic "/elsewhere").isNone
#guard (read plain twice "bool").isNone
#guard (read "r:=b.pmap(xs,twice,workers=true)").isNone
#guard (read "r:=b.pmap(xs,twice,wrong=2)").isNone
#guard (read "r:=b.pmap(xs,twice,result_type=bool)").isNone
#guard (read "r:=b.pmap(xs,twice,result_type=int)").isSome
#guard (read "r:=b.pmap(xs,unknown)").isNone

def here (n : Nat) (x : Seen) := result x && x.team == (n,0) && x.writes == serial

#guard ok (execute (read plain) inputs {(room 5) with threads := false}) (here 1)
#guard ok (execute (read plain) inputs {(room 5) with nested := true}) (here 1)
#guard ok (execute (read plain) inputs {(room 5) with work := ⟨64,⟨0,false⟩⟩}) (here 1)
#guard ok (execute (read plain) inputs {(room 5) with tasks := ⟨256,⟨1,true⟩⟩}) (here 2)
#guard ok (execute (read plain) inputs {(room 5) with created := fun _ => false}) (here 2)
#guard ok (execute (read "r:=b.pmap(xs,twice,workers=3)") inputs
    {(room 5 3) with created := fun i => i == 1}) fun x =>
  result x && x.team == (2,1) && x.writes == [16,24,0,8,32]

def failsWith (x : Option (Except String Seen)) (msg : String) := x.any fun e =>
  match e with
  | .error s => s == msg
  | _ => false

def refused := "pmap: could not allocate the output slice"
#guard failsWith (execute (read plain) inputs {(room 5) with result := ⟨4,false⟩}) refused
#guard failsWith (execute (read plain) inputs {(room 5) with result := ⟨5,true⟩}) refused
#guard failsWith (execute (read "r:=b.pmap(xs,twice,workers= -1)") [] (room 0))
  "pmap: workers must be nonnegative"
#guard ok (execute (read plain) [] (room 0)) fun x => x == {}
#guard ok (execute (read "b.pmap(xs,act,workers=2)" "act::proc(x:int){_=x}") inputs
  {(room 5) with result := ⟨0,true⟩}) fun x =>
    x.calls == 5 && x.writes.isEmpty && x.returned.isEmpty && x.destinations == 0


def pair := "Job::struct{a,b:int}\n"
def compute := "calc::proc(u,v:int)->(sum,product:int){return u+v,u*v}"
def fields := pair ++ compute
def named := "Named::struct{first,second:int}\n"
def data := [2,3,4,5,6,7]
def call := "results:=b.pmap(xs,calc,workers=2)"
def resultType (a : Option Call) := a.bind fun c => c.2.policy.result.map (·.type)
def output (x : Seen) := x.returned == [5,6,9,20,13,42] && x.calls == 3 &&
    x.writes == [32,0,16] && x.destinations == 1

#guard resultType (read call fields "Job") ==
  some (.aggregate "struct" [("sum",.native "int"),("product",.native "int")])
#guard ok (execute (read call fields "Job") data (room 3)) output
#guard ok (execute (read (call.replace "workers=2" "workers=2,result_type=Named")
  (named ++ fields) "Job") data (room 3)) output
#guard (read "r:=b.pmap(xs,calc,result_type=Named)"
  ((named.replace "second:int" "second:bool") ++ fields) "Job").isNone
#guard (read "r:=b.pmap(xs,calc,result_type=int)" fields "Job").isNone
#guard (read call fields).isNone
#guard resultType (read call (fields.replace "sum,product:int" "int,int") "Job") ==
  some (.aggregate "struct" [("v0",.native "int"),("v1",.native "int")])
#guard ok (execute (read call (pair ++ "calc::proc(t:Job)->int{return t.a+t.b}") "Job")
  data (room 3)) fun x => x.calls == 3 && x.returned == [5,9,13]
#guard (read call ("Job::struct{x:int}\n" ++ twice.replace "twice" "calc") "Job").isNone


#guard ok (execute (read call fields "Job") data (room 3) id) fun x =>
  x.returned == [5,6,9,20,13,42] && x.calls == 3 && x.destinations == 1
def trapping := "maybe::proc(b:bool)->(int,bool){return 1,b}
twice::proc(x:int)->int{return maybe(x!=3) or_panic}"
#guard failsWith (execute (read plain trapping))
  "unexpected failure\n  expression: maybe(x!=3)\n  procedure: twice\n  error: false"


end Production.Standard.General.Source.Raw.Tests.PMapCases

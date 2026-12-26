import ThorInvokePilot

namespace InvocationTests
open ThorInvokePlan ThorInvokeFrame ThorInvokeProgram
open ThorInvokeHistory (observe run)
open ThorInvokeLink (scalar)
open ThorExpressions (Pack Value Out bit)
open ThorCompositionPilot (World)
open ThorRegionCode (Stmt)
open ThorLocalTyping (atom boolean)
open ThorTyped (Key Site)
open ThorFrontInfer (Ty)
open ThorPlaceBounds (Area)
open ThorPlaceOps (ptr localAt readAt)
open ThorExpressionOps (Op)

set_option maxRecDepth 60000
set_option maxHeartbeats 40000000
set_option synthInstance.maxSize 1024

def lib : ThorValues.MathPow := fun t x y => t+x+y
def site (n : Nat) : Site := ⟨7,n,n+1⟩
def key (n : Nat) : Key := ⟨2,n,0⟩
def el := atom "int"
def fnType := atom "Step"
def int (n : Int) : Value := ⟨el,[n]⟩
def field (name : String) (d := Default.required) (t := el) : Formal := ⟨name,t,d⟩
def plain (t := el) : Actual := ⟨t,none⟩
def named (s : String) (t := el) : Actual := ⟨t,some s⟩
def one : Profile := {args := [el],results := [el]}
def unary (k : Key) (n := 1) : Call :=
  ⟨site n,.direct k,one,[field "arg"],[plain el],[]⟩
def indirect : Call := {(unary (key 0)) with dest := .indirect fnType}
def hdr (profile : Profile) (zeros : Pack) : Header :=
  {profile, cfg := {}, results := zeros.zipIdx.map (fun (v,i) => (("r",i),v))}

abbrev E := Term Op
abbrev S := Stmt E
abbrev P := Program Op
def lit (n : Int) : E := .values [int n]
def operation (o : Op) (xs : E) : E := .apply (.inl (.inl o)) xs
def math (op : ThorScalarOps.Binary) (x y : E) :=
  operation (.binary el el op) (.pair x y)
def invokeExpr (c : Call) (xs : E) : E := .apply (.inl (.inr c)) xs
def returnAt (x : E) : S := .exec (.give (site 40) x)
def nth (xs : List Area) (i : Nat) := xs[i]?.getD ⟨999,0,0,false⟩
def addr (a : Area) (t := el) : E := localAt (site 30) t a
def read (a : Area) (t := el) : E := readAt (site 31) t (addr a t)
def arg (l : Layout) (i := 0) (t := el) := read (nth l.args i) t
def setAt (a v : E) (t := el) (size := 1) : S :=
  .exec (.assign ⟨site 32,[⟨site 33,(("dest",3),t),size,some a⟩],v⟩)

def initial : World :=
  {state := {memory := {heap := {live := [true]},cells := [(0,[7,8])]}}}
def front (ds : P) (c : Call) (vs : Pack) (l := 4) (n := 8) :=
  observe (scalar false lib) lib ds c vs initial l n
def back (ds : Image Op) (c : Invoke) (vs : Pack) (l := 4) (n := 8) :=
  run (scalar true lib) lib ds c vs initial l n
def image (ds : P) := compile (fun _ => id) ds
def machine (ds : P) (c : Call) (vs : Pack) (l := 4) (n := 8) :=
  back (image ds) (prepare c) vs l n
def world : Out World → World
  | .ok w _ | .leave _ w | .diverge w => w
def result : Out World → Option Pack
  | .ok _ xs => some xs
  | _ => none
def code : Out World → Nat
  | .ok .. => 0
  | .leave k _ => k+1
  | .diverge _ => 100
def failed (r : Out World) :=
  match (world r).exit with
  | some (.stopped p e) => some (p,e)
  | _ => none
def calls (r : Out World) := (world r).state.events.filterMap fun
  | .enter _ k _ => some k
  | _ => none
def replies (r : Out World) := (world r).state.events.filterMap fun
  | .leave _ k _ => some k
  | _ => none
def live (r : Out World) := (world r).state.memory.heap.live
def other (r : Out World) := ThorPlaceMemory.cells (world r) 0
def obs (r : Out World) := (result r,code r,failed r,(world r).state)

-- Saved argument order and metadata precede any call to a body.
def tri : Profile := {args := [el,el,el],results := [el]}
def params := [field "x",field "y" (.constant (int 6)),field "z" (.constant (int 7))]
def call3 (args : List Actual) : Call := ⟨site 1,.direct (key 1),tri,params,args,[]⟩
def zFirst := call3 [named "z",named "x"]
def illegal := call3 [plain el,named "x"]
def omittedX := call3 [named "z"]
def values := [int 3,int 2]
example : marshal .w64 (plan zFirst) values = some [int 2,int 6,int 3] := by decide +kernel
example : marshal .w64 (plan zFirst) [int 3] = none := by decide +kernel
example : marshal .w64 (plan omittedX) [int 3] = none := by decide +kernel
example : plan illegal = none := by decide +kernel
example : plan (call3 [named "q"]) = none := by decide +kernel
example : plan (call3 [plain el,plain el,plain el,plain el]) = none := by decide +kernel
example : marshal .w64 (plan zFirst) [int 3,bit false] = none := by decide +kernel

def auto : Call := {zFirst with
  profile := {tri with captures := [.argument 0,.whole]}
  formals := [field "x",field "arg" (.automatic (.argument 0)),field "all" (.automatic .whole)]
  supplied := [plain el]
  original := [(.argument 0,int 11),(.whole,int 12)]}
example : marshal .w64 (plan auto) [int 3] = some [int 3,int 11,int 12] := by decide +kernel
example : plan {auto with supplied := [plain el,named "arg"]} = none := by decide +kernel
example : plan {auto with supplied := [plain el,plain el]} = none := by decide +kernel
example : plan {auto with profile := tri} = none := by decide +kernel
example : plan {auto with profile := {tri with captures := [.whole,.argument 0]}} = none :=
  by decide +kernel
example : marshal .w64 (plan {auto with original := []}) [int 3] = none := by decide +kernel
def ordinary : Call := {zFirst with
  formals := [field "x",field "y" (.callerDefault .location),field "z" (.callerDefault .whole)]
  original := [(.location,int 34),(.whole,int 78)]}
example : marshal .w64 (plan ordinary) values = some [int 2,int 34,int 3] := by decide +kernel

def plus (v : Int) : Procedure Op :=
  ⟨hdr one [int 0],fun l => returnAt (math .add (arg l) (lit v))⟩
def k1 : Key := ⟨2,0,1⟩
def k2 : Key := ⟨3,0,0⟩
def choices : P := [(key 0,plus 1),(k1,plus 10),(k2,plus 20)]
def chosen (k : Key) := machine choices indirect [handle fnType k,int 3]
example : result (chosen (key 0)) = some [int 4] := by decide +kernel
example : result (chosen k1) = some [int 13] := by decide +kernel
example : result (chosen k2) = some [int 23] := by decide +kernel
example : failed (chosen (key 9)) = some (site 1,.malformed) := by decide +kernel
example : failed (machine choices indirect [vacant fnType,int 3]) = some (site 1,.panic) :=
  by decide +kernel
example : calls (machine choices indirect [vacant fnType,int 3]) = [] := by decide +kernel
example : calls (machine choices {indirect with profile := {one with pureFn := true}}
  [handle fnType k1,int 3]) = [] := by decide +kernel
example : calls (machine choices {indirect with profile := {one with contract := 7}}
  [handle fnType k1,int 3]) = [] := by decide +kernel
example : calls (machine choices {indirect with profile := {one with convention := 7}}
  [handle fnType k1,int 3]) = [] := by decide +kernel
example : obs (chosen k1) = obs (front choices indirect [handle fnType k1,int 3]) :=
  by decide +kernel


-- Mutual recursion with a saved parameter read after the nested call.
-- Defers write through an alias into a separate generation. At a
-- suspension or trap no enclosing deferred write may run.
def external := addr ⟨0,1,1,true⟩
def countDown (target : Key) (amount : Int) : Procedure Op :=
  ⟨hdr one [int 0],fun l =>
    let x := arg l
    .deferred (setAt external x)
      (.branch (site 11) (operation (.relation el .eq) (.pair x (lit 0))) (returnAt (lit amount))
        (returnAt (math .add
          (invokeExpr (unary target 10) (math .sub x (lit 1)))
          (math .add x (lit amount)))))⟩

def cycle : P := [(key 1,countDown (key 2) 10),(key 2,countDown (key 1) 20)]
def recCall (x depth : Nat) := machine cycle (unary (key 1)) [int x] 0 depth
example : result (recCall 2 3) = some [int 43] := by decide +kernel
example : calls (recCall 3 4) = [key 1,key 2,key 1,key 2] := by decide +kernel
example : replies (recCall 3 4) = [key 2,key 1,key 2,key 1] := by decide +kernel
example : live (recCall 2 3) = [true,false,false,false] := by decide +kernel
example : other (recCall 2 3) = [7,2] := by decide +kernel
example : code (recCall 3 3) = 5 := by decide +kernel
example : other (recCall 3 3) = [7,8] := by decide +kernel
example : live (recCall 3 3) = [true,true,true,true] := by decide +kernel
example : obs (recCall 3 4) = obs (recCall 3 8) := by decide +kernel
example : obs (recCall 3 4) = obs (front cycle (unary (key 1)) [int 3]) := by decide +kernel

def ptrProfile : Profile := {args := [ptr el], results := [el]}
def writer : Procedure Op := ⟨hdr ptrProfile [int 0],fun l =>
  let dst := arg l 0 (ptr el)
  .deferred (setAt dst (lit 61)) (.seq (setAt dst (lit 41)) (returnAt (readAt (site 25) el dst)))⟩
def writeCall : Call :=
  ⟨site 4,.direct (key 2),ptrProfile,[field "dest" .required (ptr el)],[plain (ptr el)],[]⟩
def pointer (r i : Nat) := ThorPlaceBounds.pointer (ptr el) ⟨r,i,1,true⟩
def writes := machine [(key 2,writer)] writeCall [pointer 0 0]
example : result writes = some [int 41] := by decide +kernel
example : other writes = [61,8] := by decide +kernel
example : live writes = [true,false] := by decide +kernel
example : result (machine [(key 2,writer)] writeCall [pointer 77 0]) = none := by decide +kernel

def pair : Profile := {args := [el],results := [el,el]}
def pairCall : Call := {(unary (key 1)) with profile := pair}
def consumer : Procedure Op := ⟨hdr pair [int 0,int 0],fun l =>
  let x := nth l.args 0
  -- Return a callee's snapshot together with a load from the caller frame
  -- after that callee's defer has run.
  returnAt (.pair (invokeExpr writeCall (addr x)) (read x))⟩
def forwarded : Procedure Op :=
  ⟨hdr pair [int 0,int 0],fun l => returnAt (invokeExpr pairCall (arg l))⟩
def shared : P := [(key 1,consumer),(key 2,writer),(key 3,forwarded)]
def passThrough : Call := {pairCall with dest := .direct (key 3)}
def pairRun := machine shared passThrough [int 9]
example : result pairRun = some [int 41,int 61] := by decide +kernel
example : calls pairRun = [key 3,key 1,key 2] := by decide +kernel
example : live pairRun = [true,false,false,false] := by decide +kernel
example : other pairRun = [7,8] := by decide +kernel
example : obs pairRun = obs (front shared passThrough [int 9]) := by decide +kernel

-- Snapshot a native result before deferred replacement, but promote
-- all backed slots after deferred replacement for an owned tuple.
def returnTuple (late : Bool) : Procedure Op :=
  ⟨{(hdr {pair with pureFn := late} [int 0,int 0]) with promoted := late},fun l =>
    .deferred (setAt (addr (nth l.results 0)) (lit 6))
      (returnAt (.pair (arg l) (lit 7)))⟩
def tupleRun (late : Bool) := machine [(key 1,returnTuple late)]
  {pairCall with profile := {pair with pureFn := late}} [int 3]
example : result (tupleRun false) = some [int 3,int 7] := by decide +kernel
example : result (tupleRun true) = some [int 6,int 7] := by decide +kernel

-- Re-read the handle after assignment between calls.
def combine : Profile := {args := [fnType,el], results := [el,el]}
def chooseCall (args : List Actual) : Call :=
  ⟨site 13,.direct (key 3),combine,
    [field "f" (.constant (handle fnType k1)) fnType,field "x"],args,[]⟩
def twice : Procedure Op :=
  ⟨hdr combine [int 0,int 0],fun l =>
    let f := arg l 0 fnType
    let x := arg l 1
    let call := invokeExpr indirect (.pair f x)
    .seq (setAt (addr (nth l.results 0)) call)
      (.seq (setAt (addr (nth l.args 0) fnType) (.values [handle fnType k2]) fnType 3)
        (returnAt (.pair (read (nth l.results 0)) call)))⟩
def callbacks := (key 3,twice)::choices
def defaults := machine callbacks (chooseCall [named "x"]) [int 5]
def overrideCall := chooseCall [named "x",named "f" fnType]
def explicit := machine callbacks overrideCall [int 5,handle fnType (key 0)]
example : result defaults = some [int 15,int 25] := by decide +kernel
example : calls defaults = [key 3,k1,k2] := by decide +kernel
example : result explicit = some [int 6,int 25] := by decide +kernel
example : calls explicit = [key 3,key 0,k2] := by decide +kernel
example : failed (machine callbacks overrideCall [int 5,vacant fnType]) =
    some (site 1,.panic) := by decide +kernel
example : obs explicit = obs (front callbacks overrideCall [int 5,handle fnType (key 0)]) :=
    by decide +kernel

-- Two independent frontiers. Completed children retire one generation
-- each. Suspension in either dimension leaves the caller pending.
def looping : Procedure Op := ⟨hdr one [int 0],fun l =>
  .deferred (setAt external (lit 66))
    (.seq (.loop ⟨site 70,17,none⟩ (fun i => .values [bit (i < 2)])
        (.exec (.effect (invokeExpr (unary (key 1)) (arg l)))) .skip)
      (returnAt (arg l)))⟩
def mixed : P := (key 3,looping)::cycle
def matrix (n loops depth : Nat) :=
  let c := unary (key 3)
  let xs := [int n]
  let a := front mixed c xs loops depth
  let b := machine mixed c xs loops depth
  (decide (obs a = obs b),result b,code b,calls b,replies b,other b,live b)
example : matrix 0 3 2 = (true,some [int 0],0,[key 3,key 1,key 1],
    [key 1,key 1,key 3],[7,66],[true,false,false,false]) := by decide +kernel
example : matrix 0 2 2 = (true,none,5,[key 3,key 1,key 1],
    [key 1,key 1],[7,0],[true,true,false,false]) := by decide +kernel

-- Return an error status through the caller's handler. Prefix results
-- are initialized by the caller. Both successful returns run cleanup.
def propagate (tag : Int) : Procedure Op :=
  ⟨{(hdr pair [int 0,int 0]) with handler := fun _ => .propagate (site 37) el},fun l =>
    .deferred (setAt external (lit 31))
      (.seq (.exec (.effect (.recover ⟨el,true,some 0⟩
        (invokeExpr pairCall (arg l)) (lit 88)))) (returnAt (.pair (lit 13) (lit tag))))⟩
def recoverRun (status : Int) (depth := 3) :=
  machine [(key 1,⟨hdr pair [int 0,int 0],fun l =>
    .deferred (setAt external (lit 32)) (returnAt (.pair (arg l) (lit status)))⟩),
    (key 3,propagate 0)] passThrough [int 3] 0 depth
example : result (recoverRun 5) = some [int 0,int 5] := by decide +kernel
example : result (recoverRun 0) = some [int 13,int 0] := by decide +kernel
example : other (recoverRun 5) = [7,31] := by decide +kernel
example : replies (recoverRun 5) = [key 1,key 3] := by decide +kernel
example : other (recoverRun 5 1) = [7,8] := by decide +kernel
def abortCode (n : Nat) := code (deliver 1 (key 1) (site 1) one ⟨.abort n,initial⟩)
example : abortCode 3 = 4 ∧ abortCode 4 = 5 ∧ abortCode 5 = 1 := by decide +kernel
example : (ThorRegionExit.signal 0 (int 5) initial).1 = 5 := by decide +kernel


-- Even an argument that replaces the callback cannot change which
-- procedure the current call invokes. The next call sees the write.
def replaceProfile : Profile := {args := [ptr fnType], results := [el]}
def replaceCall : Call := ⟨site 52,.direct (key 4),replaceProfile,
  [field "p" .required (ptr fnType)],[plain (ptr fnType)],[]⟩
def replaceProc : Procedure Op := ⟨hdr replaceProfile [int 0],fun l =>
  .seq (setAt (arg l 0 (ptr fnType)) (.values [handle fnType k2]) fnType 3)
    (returnAt (lit 5))⟩
def capture (early : Bool) : Procedure Op :=
  ⟨hdr combine [int 0,int 0],fun l =>
    let slot := addr (nth l.args 0) fnType
    let change := invokeExpr replaceCall slot
    let call := fun x => invokeExpr indirect (.pair (arg l 0 fnType) x)
    if early then returnAt (.pair (call change) (call (lit 5)))
    else .seq (.exec (.effect change)) (returnAt (.pair (call (lit 5)) (call (lit 5))))⟩
def rebind (early : Bool) : P := (key 3,capture early)::(key 4,replaceProc)::choices
def defaultF := chooseCall [named "x"]
def before := machine (rebind true) defaultF [int 5]
example : result before = some [int 15,int 25] := by decide +kernel
example : calls before = [key 3,key 4,k1,k2] := by decide +kernel
example : obs before = obs (front (rebind true) defaultF [int 5]) := by decide +kernel

-- Independently altered targets, all with the correct result shape.
example : result (machine (rebind false) defaultF [int 5]) ≠ result before := by decide +kernel
def wrongKey := {(prepare (unary k1)) with dest := .direct k2}
example : result (back (image choices) wrongKey [int 3]) ≠
    result (front choices (unary k1) [int 3]) := by decide +kernel
def pack3 : P := [(key 1,⟨hdr tri [int 0],fun l =>
  returnAt (math .add (arg l 1) (math .sub (arg l 0) (arg l 2)))⟩)]
def misplaced := {(prepare zFirst) with
  moves := some ⟨2,[(el,.argument 0),(el,.literal (int 6)),(el,.argument 1)]⟩}
example : result (back (image pack3) misplaced values) ≠
    result (front pack3 zFirst values) := by decide +kernel
def missingCleanup : Procedure Op := ⟨writer.header,fun l =>
  .seq (setAt (arg l 0 (ptr el)) (lit 41)) (returnAt (lit 41))⟩
def missing := machine ((key 2,missingCleanup)::shared) passThrough [int 9]
example : result missing = some [int 41,int 41] ∧ result missing ≠ result pairRun :=
  by decide +kernel
def stale : Procedure Op := {(returnTuple true) with
  header := {(returnTuple true).header with promoted := false}}
example : result (machine [(key 1,stale)]
    {pairCall with profile := stale.header.profile} [int 3]) ≠ result (tupleRun true) :=
  by decide +kernel
def flipped : Procedure Op := ⟨consumer.header,fun l =>
  .seq (setAt (addr (nth l.results 0)) (invokeExpr writeCall (addr (nth l.args 0))))
    (returnAt (.pair (arg l) (read (nth l.results 0))))⟩
example : result (machine ((key 1,flipped)::shared) passThrough [int 9]) =
    some [int 61,int 41] := by decide +kernel

-- Bad frames and malformed tuples never reach a successful return.
def broken (h : Header) (s : S) := machine [(key 1,⟨h,fun _ => s⟩)] pairCall [int 0]
example : calls (broken (hdr pair [int 0]) .skip) = [] := by decide +kernel
example : calls (broken {(hdr pair [int 0,int 0]) with promoted := true} .skip) = [] :=
    by decide +kernel
example : result (broken consumer.header (returnAt (lit 1))) = none := by decide +kernel
example : result (broken consumer.header .skip) = none := by decide +kernel
def trapped := broken consumer.header (.deferred (setAt external (lit 44))
    (.exec (.effect (invokeExpr indirect (.values [vacant fnType,int 5])))))
example : failed trapped = some (site 1,.panic) ∧ other trapped = [7,8] ∧ replies trapped = [] :=
  by decide +kernel

-- A nil slot must have exactly the same width as a bound slot. The
-- adjacent argument and both returned values must remain intact.
def roundTrip : Procedure Op := ⟨hdr combine [int 0,int 0],fun l =>
  let f := addr (nth l.args 0) fnType
  .seq (setAt f (.values [handle fnType k1]) fnType 3)
    (.seq (setAt (addr (nth l.results 0)) (invokeExpr indirect (.pair (arg l 0 fnType) (arg l 1))))
      (.seq (setAt f (.values [vacant fnType]) fnType 3)
        (returnAt (.pair (read (nth l.results 0)) (arg l 1)))))⟩
def rebound := machine ((key 3,roundTrip)::choices) overrideCall [int 5,vacant fnType]
example : result rebound = some [int 15,int 5] := by decide +kernel
example : ThorPlaceMemory.cells (world rebound) 1 = [0,0,0,5,15,5] := by decide +kernel
example : select (.indirect fnType) [handle fnType ⟨0,0,0⟩] = some (⟨0,0,0⟩,[]) :=
    by decide +kernel

-- A two-result operand is evaluated once and flattened into two
-- separate parameters. The producer's write must precede both loads.
def binary : Profile := {args := [el,el],results := [el]}
def takePair : Call := ⟨site 71,.direct (key 10),binary,
  [field "x",field "y"],[plain el,plain el],[]⟩
def subtract : Procedure Op := ⟨hdr binary [int 0],fun l =>
  returnAt (math .sub (arg l) (arg l 1))⟩
def bridge : Procedure Op := ⟨hdr one [int 0],fun l =>
  returnAt (invokeExpr takePair (invokeExpr passThrough (arg l)))⟩
def chained : P := (key 10,subtract)::(key 11,bridge)::shared
def through := machine chained (unary (key 11)) [int 3]
example : result through = some [int (-20)] := by decide +kernel
example : calls through = [key 11,key 3,key 1,key 2,key 10] := by decide +kernel
example : obs through = obs (front chained (unary (key 11)) [int 3]) := by decide +kernel

def request : ThorExpressionLink.Port := ⟨site 1,key 1,sig zFirst⟩
def portRun (c : Call) := ThorInvokeLink.nativeInterface (scalar true lib) lib (image pack3)
  2 3 (fun _ => c) request values initial
example : result (portRun zFirst) = some [int 5] := by decide +kernel
example : calls (portRun {zFirst with site := site 2}) = [] := by decide +kernel
example : calls (portRun {zFirst with dest := .direct (key 2)}) = [] := by decide +kernel
example : calls (portRun {zFirst with supplied := [named "x"]}) = [] := by decide +kernel
example : failed (portRun {zFirst with site := site 2}) = some (site 1,.malformed) :=
  by decide +kernel

def text := atom "string"
def omitted : Call := {auto with
  profile := {args := [el,text], results := [], captures := [.argument 0]}
  formals := [field "a" (.constant (int 8)),field "e" (.automatic (.argument 0)) text]
  supplied := []
  original := [(.argument 0,⟨text,[]⟩)]}
example : marshal .w64 (plan omitted) [] = some [int 8,⟨text,[]⟩] := by decide +kernel
example : plan {omitted with
    formals := [field "a",field "e" (.automatic (.argument 1)) text]
    profile := {omitted.profile with captures := [.argument 1]}} = none := by decide +kernel
example : plan {omitted with formals := [field "a",field "a" (.automatic (.argument 0)) text]}
    = none := by decide +kernel

-- Both smaller interfaces of the original composition pilot.
open ThorInvokePilot (first program kinds)
def previous (ts : List Ty) (n : Int) := ThorInvokePilot.back lib program (site 11) first ts n initial
example : result (previous kinds 9 0 1) = some [int 0,bit false] := by decide +kernel
example : result (previous kinds 9 0 0) = none := by decide +kernel
example : failed (previous [el] 9 0 1) = some (site 11,.malformed) := by decide +kernel
example : result (ThorInvokePilot.back lib [(first,ThorInvokePilot.echo)] (site 11) first
    [el] (-4) initial 0 1) = some [int (-4)] := by decide +kernel
example : ThorInvokePilot.encode (.owner 7) = ⟨ThorCompositionPilot.dyn,[7]⟩ :=
    by decide +kernel

end InvocationTests


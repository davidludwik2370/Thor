import ThorParsedFit
namespace BindingTests
open ThorInput (word)
open ThorFrontInfer (Ty Actual)
open ThorFrontDispatch (Signature select Choice)
open ThorFrontDiscovery (Image)
open ThorParsedGraph (construct)
open ThorParsedTargets (target check)
open ThorParsedResolve (point)
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

def single (s : String) : Image :=
  {disk := [⟨"input","main.thor",word ("package main\n" ++ s ++ "\n")⟩],system := "darwin",arch := "arm64"}
def regular (s : String) := construct (single s) "input" [] 32 32

def int := Ty.atom "int" false
def flag := Ty.atom "bool" false
def fixed (i : Nat) (ty : Ty) : Signature := ⟨(0,i),[⟨"x",ty,.required⟩],ty⟩
def generic : Signature := ⟨(0,7),[⟨"x",.bind "T",.required⟩],.use "T"⟩
def actual (ty : Ty) : Actual := ⟨(0,1),ty,none,false⟩
def picked (ss : List Signature) (arg : Ty) :=
  (select ss [actual arg]).map (fun x => (x.signature.atProc.2,x.result))
example : picked [generic,fixed 2 int,fixed 3 flag] int = [(2,int)] ∧
    picked [fixed 3 flag,fixed 2 int,generic] int = [(2,int)] ∧
    picked [fixed 2 int,fixed 3 int,generic] int = [(2,int),(3,int)] ∧
    picked [fixed 2 int,fixed 3 int,generic] flag = [(7,flag)] ∧
    picked [fixed 2 int] flag = [] := by decide +kernel

def nested := "f :: proc(n:int)->int {total := n; {n := n+1; total+=n}; return total + n}\nmain :: proc(){}"
#guard match regular nested with
  | some (w,fs,e::_) =>
    let p := ThorSemanticScope.project fs
    let add := fun (i : Nat) => do
      let (.enabled,some t) ← point w.catalog (0,i) | none
      ThorFrontProject.address p t
    let uses := e.2.1.refs.filter (fun r => [54,66,85].contains r.1)
    let locs := ((ThorFrontProject.fetch p 0).map fun idx =>
      idx.wire.zipIdx.filterMap fun (r,i) =>
        if r.kind == "Ident" && [54,66,85].contains r.span.1 then add i else none)
    uses == [(54,0,23),(66,0,49),(85,0,23)] && locs == some [(0,23),(0,49),(0,23)]
  | _ => false

def polymorphic := "id :: fn(x:$T)->T {x}\nwork :: proc(n:int,b:bool){_=id(n);_=id(b)}\nmain :: proc(){}"
#guard match regular polymorphic with
  | some (w,fs,es) =>
    let ids := es.map Prod.fst
    let specs := ids.filter (fun k => !k.env.isEmpty)
    let valid := es.all (check w.catalog fs)
    let wrong := es.any fun e => e.2.1.uses.any fun u =>
      let moved := {u with target := (u.target.1+1,u.target.2)}
      check w.catalog fs (e.1,{e.2.1 with uses := [moved]},e.2.2)
    match specs with
    | [a,b] => a.proc == b.proc && a.env != b.env &&
       ThorParsedTypes.key es a != ThorParsedTypes.key es b && valid && !wrong
    | _ => false
  | _ => false

def branches := "when #config(WIDE,true) {f :: proc(a: int)->int {return a+1}} else {f :: proc(a:int)->int {return a+2}}\nmain :: proc(){_=f(3)}"
def arms (b : Bool) := (ThorParsedTargets.derive (single branches) "input" [("WIDE",b)] 8 8).map
  (fun x => x.2.2.map fun e => e.1.proc)
#guard (arms true).isSome && (arms false).isSome && arms true != arms false
#guard (ThorParsedTargets.derive (single nested) "input" [] 1 10).isNone
#guard (ThorParsedTargets.derive (single nested) "input" [] 3 10).isSome
#guard (regular "main :: proc(){x := missing(2)}").isNone
#guard (regular "main :: proc( { }").isNone
#guard (regular "a :: proc(x:int)->int{return x}\nb :: proc(x:int)->int{return x}\ng :: proc{a,b}\nmain :: proc(){_=g(2)}").isNone
#guard (regular "a :: proc(x:int)->int{return x}\nb :: proc(x:bool)->int{return 1}\ng :: proc{a,b}\nmain :: proc(){_=g(2)}").isSome

end BindingTests

namespace BindingTests
-- Resolving the same text in opposite arms must not leave either the
-- inactive call or its target visible.
def conditionalCall := "id :: proc(n:int)->int{return n}\nmain :: proc(){when #config(WIDE,true){_=id(1)}else{_=id(2)}}"
def statuses (b : Bool) :=
  (ThorParsedGraph.construct (single conditionalCall) "input" [("WIDE",b)] 12 24).map fun (w,fs,_) =>
    let rows := (ThorFrontProject.fetch (ThorSemanticScope.project fs) 0).map ThorFrontProject.Index.wire
    (rows.getD []).filterMap fun (r : ThorIndexFrontend.Row) =>
      if r.kind == "Call" then some (ThorParsedTargets.target w.catalog fs (0,r.span.1)).isSome else none
-- The first Call is the #config directive itself. It has no runtime target.
#guard statuses true == some [false,true,false]
#guard statuses false == some [false,false,true]
end BindingTests

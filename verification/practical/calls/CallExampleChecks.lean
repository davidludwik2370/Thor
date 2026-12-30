import CallJoin
import CleanupWitness
import CleanupCaseChecks

namespace Practical.Calls.Example
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Cases Linking
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def root : Callee := (("caller",1,1),[])
def key (i : Nat) : Callee := (("make",7,4),[("N",⟨"int",[i],[]⟩)])
def captured : Targets.Expr Callee :=
  .bind (.choose (.literal (some (key 1))) (.literal (some (key 2))))
    (.bind (.slot 0) (.bind (.literal none) (.slot 1)))

def use : Graph.Use := ⟨1,some 0,[],captured,true,true⟩
def bytes := Ground.slice (.native "u8")
def helper : Head Ground :=
  ⟨key 0,true,"odin",[⟨"x",("make",7,8),{type := bytes,permission := .readOnly}⟩],
    [{type := bytes}]⟩
def types (i : Nat) : Head Ground := if i == 0 then
  ⟨root,true,"odin",[⟨"cb",("caller",1,8),{type := helper.signature.key}⟩],[]⟩
  else helper

def allocated := claim empty 42 6 (Program.payload 8)
def args : Activation.Input := ⟨allocated.2,[issued allocated.1 42]⟩
def expired : Activation.Input := {args with heap := retire args.heap allocated.1.base}

def make (id : Nat) (copy := false) : Activation.Code :=
  {cmd := seq [touch first,.action (.alloc second id 8),publish [second]],copy}
def node (n : Nat) : Graph.Node Activation.Code :=
  {key := key n,family := 1,code := make n (n == 2),effects := [.allocation]}
def main : Graph.Node Activation.Code :=
  {key := root,family := 0,code := {cmd := .skip},calls := [use]}
def catalog (children : List (Graph.Node Activation.Code)) : Graph.Catalog Activation.Code :=
  ⟨types,main::children,⟨⟨fun _ => False,fun _ _ => False,fun _ => False⟩,fun _ _ => False⟩⟩
def both := catalog [node 1,node 2]
def caller (k : Cmd) : Resume.Caller := ⟨args.heap,[],{},fun _ => dest,k,64,false⟩
def release := caller (seq [touch dest,free dest])

theorem reaches (j : Nat) (one : j = 1 ∨ j = 2) :
    Targets.Eval use.env use.expr (some (key j)) ∧
    Functions.Reaches (Graph.model both (Activation.body args)) root (key j) := by
  have pick : Targets.Eval use.env use.expr (some (key j)) := by
    rcases one with rfl|rfl
    · exact .save (.left .value) (.save (.read rfl) (.save .value (.read rfl)))
    · exact .save (.right .value) (.save (.read rfl) (.save .value (.read rfl)))
  exact ⟨pick,.via (e := Graph.edge both root use (key j)) .start
    ⟨root,main,use,key j,rfl,List.mem_cons_self,rfl,pick,rfl⟩⟩

theorem typechecked : Graph.slots both := by
  intro r mem u inside
  simp only [both,catalog,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · have eq : u = use := List.mem_singleton.mp inside
    subst u
    exact ⟨rfl,_,rfl,rfl⟩
  · contradiction
  · contradiction

theorem complete : Functions.obligations (Graph.model both (Activation.body args)) root :=
  Activation.assembled (ban := false) (by decide +kernel) typechecked

theorem continuations : Dispatch.check both use args release ∧
    Dispatch.check both use args (caller (publish [dest])) ∧
    Dispatch.check both use args (caller (later dest)) := by decide +kernel

theorem entries (j serial : Nat) (one : j = 1 ∨ j = 2) :
    ∃ row locals, Graph.find both (key j) = some row ∧
      (Graph.head both row).enter args.args serial = some locals ∧
      locals.map Linking.Input.value = args.args ∧
      Functions.PureBody (Activation.body args row.code) ∧ Resume.verify args row.code release false := by
  have site : Join.Site both root use := ⟨⟨main,rfl,List.mem_cons_self⟩,rfl⟩
  obtain ⟨row,locals,found,_,_,placed,values,_,_,pure,paid⟩ :=
    Join.enters site typechecked continuations.1 (reaches j one).1 serial
  exact ⟨row,locals,found,placed,values,pure,paid⟩

-- Run each actual arm. The second specialization copies the result,
-- so the resumed release must use generation 3, never scratch generation 2.
def released (n : Nat) := do
  let r ← Graph.find both (key n)
  let p := Activation.review args r.code
  let t ← Witness.run p (fun _ => 0) 64 (Activation.start args r.code)
  let c ← p.output t.last t.vs
  let last ← Witness.run (Resume.policy release) (fun _ => 0) 64 (Resume.resume release c)
  return Witness.ended last

theorem observed : released 1 = some [⟨1,2,0⟩] ∧ released 2 = some [⟨2,3,0⟩] := by decide +kernel

-- missing
#guard !SourceLink.covers [key 1] use && !Dispatch.check (catalog [node 1]) use args release &&
  !Dispatch.check (catalog [node 1,node 3]) use args release &&
  !Dispatch.check (catalog [node 1,node 2,node 2]) use args release &&
  !Dispatch.check (catalog [node 1,{node 2 with family := 0}]) use args release &&
  !Dispatch.check both use {args with args := []} release &&
  !Dispatch.check both use expired release

-- incorrectOwner
#guard !Dispatch.check both use args (caller .skip) &&
  !Dispatch.check both use args (caller (seq [free dest,free dest])) &&
  !Dispatch.check both use args (caller (seq [free dest,touch dest])) &&
  !Dispatch.check both use args (caller (.action (.release dest (some 1)))) &&
  !Dispatch.check both use args (caller (seq [later dest,publish [dest]])) &&
  !Dispatch.check both use args {release with fuel := 1}

-- bypass
#guard !Dispatch.check both {use with expr := .unknown} args release &&
  !Dispatch.check both {use with expr := .literal none,guarded := false} args release &&
  Dispatch.check both {use with expr := .literal none} args release &&
  Dispatch.check both {use with expr := .unknown,active := false} expired release &&
  !Dispatch.check both {use with expr := .slot 0} args release

end Practical.Calls.Example

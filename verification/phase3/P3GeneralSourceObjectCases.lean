import P3GeneralSourceObjectRead
import P3GeneralSourceServiceFixture
import P3GeneralSourceShareCases

namespace Production.Standard.General.Source.Raw.Tests.ObjectCases
open PartC RequestTests Process Request Resolved.Core Sequence.Fold
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 22000000

def uses := "import b \"thor:basic\""
def node := "Node::struct{value:int,next:^Node}"
def original (call := "b.deepclone(x)") (ty := "Node") (extra := node) (imports := uses)
    (cmd := "run") (l := Service.Library.basic) (actual := "/src/runtime/basic") :
    Option (Σ c : Body.Context, Objects.Request c) := do
  let dst := if call.contains "free" then "err" else "result,err"
  let src := extra ++ "\nsample::proc(x:^" ++ ty ++ "){" ++ dst ++ ":=" ++ call ++ "}"
  let (c,env,expr) ← serviceCall src imports cmd l actual
  return ⟨c,← Objects.request c env expr⟩

def pass (root : Item) (h : Heap) (code : Option (Σ c : Body.Context, Objects.Request c))
    (io : Objects.Resources := {}) (fuel := 80) : Option Objects.Reply := do
  let ⟨c,r⟩ ← code
  let [param] := c.head.inputs | none
  let env : Equations.Layout.Activation Item := ⟨c.head.key.1,
    [(slot (param.binder,c.head.key.2) false 0,root)],0,[]⟩
  let a ← Objects.project r
  let term := Equations.Layout.instantiate r.arg.code env
  let [x] ← probeArguments a term | none
  Objects.visit (Objects.advance (← Objects.input r x io h)) fuel .start

def initial : Heap := ⟨Literal.initial,1⟩
def self : Ref := ⟨5,1,0⟩
def record (r : Ref) := overwrite 8 (Graph.node 16 37) 8 (Graph.pointer r)
def cycle := (claim initial 5 0 (record self)).2
def copied : Ref := ⟨0,2,0⟩
def one := Sharing.pointer self
def nilPtr : Item := .data (.record ⟨"pointer",List.replicate 8 0,[]⟩)

def ok (r : Option Objects.Reply) (p : Option Ref → Heap → Bool) :=
  r.any fun x => match x.result with
    | .ok y => p y x.heap
    | _ => false

def fault (r : Option Objects.Reply) (e : Objects.Fault) (h : Heap) :=
  r.any fun x => match x.result with
    | .error y => y == e && x.heap == h
    | _ => false

def roundTrip (cmd : String) : Bool :=
  ok (pass one cycle (original "b.deepclone(source=x)" "Node" node uses cmd)) fun d h =>
    d == some copied && h.shared.objects.lookup self == some (record self) &&
      h.shared.objects.lookup copied == some (record copied) &&
      ok (pass (Sharing.pointer copied) h (original "b.deepfree(root=x)" "Node" node uses cmd))
        fun y k => y.isNone && k.shared == cycle.shared && k.next == 3

#guard (original "b.deepclone(x)").isSome
#guard roundTrip "run"
#guard roundTrip "build"
#guard roundTrip "vet"

#guard (original "b.deepclone(root=x)").isNone
#guard (original "b.deepfree(source=x)").isNone
#guard (original "b.deepclone(x)" "Node" node uses "run" .basic "/p/basic").isNone
#guard (original "deepclone(x)" "Node" node "import _ \"thor:basic\" / deepclone").isSome
#guard (original "deepclone(x)" "Node" (node ++ "\ndeepclone::proc(x:^Node){}")
  "import * \"thor:basic\"").isNone
#guard ok (pass one cycle (original "g.deepclone(x)" "Node" node
  "import g \"thor:graph\"" "run" .graph "/src/runtime/graph")) fun r _ => r == some copied
#guard (pass one cycle (original "b.deepclone(x)") {} 2).isNone
#guard (pass (Sharing.pointer ⟨5,2,0⟩) cycle (original "b.deepclone(x)")).isNone
#guard fault (pass one cycle (original "b.deepclone(x)") {valid := false}) .invalidAllocator cycle
#guard fault (pass one cycle (original "b.deepfree(x)") {scratch := false}) .allocationFailed cycle
#guard fault (pass one cycle (original "b.deepfree(x)") {refused := [self]}) .freeFailed cycle
#guard fault (pass one cycle (original "b.deepclone(x)") {failAfter := some 0}) .allocationFailed cycle
#guard ok (pass nilPtr cycle (original "b.deepfree(x)") {valid := false}) fun x k =>
  x.isNone && k == cycle

-- Unsupported indirect storage is checked at the type level, even
-- though the actual child is nil. Nil roots skip the runtime check.
def unsuitable := "Child::struct{p:rawptr}\nNode::struct{child:^Child}"
def clean := (claim initial 5 0 (Graph.node 8 0)).2
#guard fault (pass one clean (original "b.deepclone(x)" "Node" unsuitable)) .unsupportedType clean
#guard fault (pass one clean (original "b.deepfree(x)" "Node" unsuitable)) .unsupportedType clean
#guard ok (pass nilPtr clean (original "b.deepclone(x)" "Node" unsuitable)
  {valid := false}) fun x h => x.isNone && h == clean
#guard (original "b.deepclone(x)" "rawptr" "").any (fun x => Objects.denied x.2.ty)
#guard (pass nilPtr clean (original "b.deepclone(x)" "rawptr" "")).isNone

-- Exercise the shared snapshot client with ordinary graph discovery,
-- including replacement, cleanup of the private copies and the source.
def shared : Option Bool := do
  let ⟨c,_⟩ ← original "b.deepclone(x)" "int" ""
  let io := Objects.support ShareCases.available (Objects.language c.src c.answers) {} 20
  let (out,s) ← ShareCases.copies io
  return out.isOk && s.heap.next == 6 && s.pools.all (·.2.cells.isEmpty) &&
    s.heap.shared.owners == [(⟨8,1,0⟩,8)] &&
    s.heap.shared.objects.map Prod.fst == [⟨8,1,0⟩]
#guard shared == some true


end Production.Standard.General.Source.Raw.Tests.ObjectCases

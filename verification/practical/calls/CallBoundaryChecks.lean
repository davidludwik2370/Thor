import CallExampleChecks
import CallContractChecks
import CallCycle
import CallLedger

namespace Practical.Calls.Boundary
open PartC Production Production.Standard Production.Standard.General
open Practical.Cleanup Program Cases Example
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def idle : Activation.Code := {cmd := .skip}
def lateRead := {idle with cmd := .choose .skip (seq [touch first,.trap])}
def stale : Activation.Input := {args with heap := Flow.reissue args.heap allocated.1.base 6}
def shrink := {args with args := [issued {allocated.1 with size := 9} 42]}

-- header
#guard Activation.accepts expired true idle &&
  !Activation.accepts expired false {idle with inspected := false} &&
  !Activation.accepts expired false lateRead &&
  !Activation.accepts stale false lateRead &&
  !Activation.accepts shrink false lateRead &&
  Activation.accepts args true lateRead &&
  !Activation.accepts expired false {idle with cmd := seq [bind second first,touch second]} &&
  !Activation.accepts expired false {idle with fuel := 0}

-- The first callback never reads. A successful first call must not
-- supply entry evidence for the second, which does read under an alias.
def predicate (f : Activation.Code) : Activation.Code :=
  {f with cmd := seq [f.cmd,.action (.mark 0 true),.action (.output [.status 0] true)]}

def pair (a b : Activation.Code) :=
  {catalog [{node 1 with code := predicate a,effects := []},
    {node 2 with code := predicate b,effects := []}] with
    types := fun i => if i == 1 then {helper with outputs := [{type := .native "bool"}]} else types i}

-- indirect
#guard Dispatch.check (pair idle idle) use expired {caller .skip with entry := expired.heap} &&
  !Dispatch.check (pair idle lateRead) use expired {caller .skip with entry := expired.heap} &&
  !Dispatch.check (pair lateRead idle) use expired {caller .skip with entry := expired.heap} &&
  !Dispatch.check (pair idle idle) {use with expr := .choose captured .unknown}
    expired {caller .skip with entry := expired.heap} &&
  !Dispatch.check (pair idle {idle with cmd := free first}) use args (caller .skip)

-- resultShape
#guard !Dispatch.check (catalog [{node 1 with code := idle},node 2]) use args (caller .trap) &&
  !Dispatch.check (catalog [node 1,{node 2 with code := predicate idle}]) use args
    (caller .trap) && Dispatch.check (pair idle lateRead) use args (caller .skip)

-- The allocation label and the actual generation changes are checked
-- independently. An empty declared effect set cannot hide a helper.
def scratch := {idle with cmd := seq [one second,free second]}
def quiet := Graph.validate (pair idle idle) (Activation.accepts args) true root
-- effects
#guard quiet && !Graph.validate (pair idle scratch) (Activation.accepts args) true root &&
  Graph.validate (pair idle scratch) (Activation.accepts args) false root &&
  !Graph.validate both (Activation.accepts args) true root &&
  !Graph.validate (catalog [node 1,{node 2 with effects := [.unknownTarget]}])
    (Activation.accepts args) false root &&
  !Graph.validate (catalog [node 1]) (Activation.accepts args) false root &&
  !Graph.validate (catalog [node 1,node 2]) (Activation.accepts args) false (key 9)

def declaration : Site := ("helper",2,1)
def inlineArg : Application.Inline := ⟨declaration,[declaration],[declaration],[]⟩
def defaultAt (_ : Site) := some (some (key 1))

-- defaultProvider
#guard Application.callback none true inlineArg defaultAt == some (some (key 1)) &&
  Application.callback (some none) true inlineArg defaultAt == some none &&
  (Application.callback none false inlineArg defaultAt).isNone &&
  (Application.callback none true {inlineArg with capturesRuntime := [declaration]} defaultAt).isNone &&
  (Application.callback none true {inlineArg with inputBinders := []} defaultAt).isNone &&
  (Application.reorder [[1],[0]] [[12],[11]] 2 [] == some [11,12]) &&
  (Application.reorder [[0]] [[11]] 2 [(1,12)] == some [11,12]) &&
  (Application.reorder [[0]] [[11]] 2 [(0,12)]).isNone

theorem dependentType :
    Application.supply [.procedure helper] none (.resultOf 0 [bytes]) = some bytes ∧
    Application.supply [.procedure helper] none (.resultOf 0 [.native "int"]) = none ∧
    Application.supply [] none (.resultOf 0 [bytes]) = none := by
  refine ⟨Application.fromCall (decl := helper) rfl ⟨rfl,rfl,rfl⟩,?_,rfl⟩
  simp [Application.supply,Application.infer,Application.Binding.probe,helper,Linking.Head.signature,bytes]

theorem nestedQuery (n : Nat) :
    Application.infer [.plain bytes, .procedure helper] (.sliceOf (.arrayOf n (.resultOf 1 [bytes]))) =
      some (.slice (.fixed n bytes)) :=
  Binding.nested (decl := helper) (args := [bytes]) (t := bytes) ⟨rfl,rfl,rfl⟩ [.plain bytes] n

-- A fallback target is still subject to the actual contract. The
-- failure changes only the second continuation, after a valid take.
def recorded (k : Callee) : Option Contracts.Observed :=
  if k = key 1 ∨ k = key 2 then
    some ⟨k,ContractChecks.site,ContractChecks.released⟩
  else none

def expected : Contracts.Request :=
  ⟨fun _ => some HandoffChecks.summary,ContractChecks.site.call,4,ContractChecks.released.before⟩

-- secondContract
#guard Contracts.review use expected recorded &&
  !Contracts.review use expected (fun k => if k = key 2 then none else recorded k) &&
  !Contracts.review use expected (fun k => if k = key 2 then
    some ⟨k,ContractChecks.site,HandoffChecks.frame⟩ else recorded k) &&
  !Contracts.review use expected (fun _ => recorded (key 1)) &&
  !Contracts.review use {expected with call := ("other",5,9)} recorded &&
  !Contracts.review use {expected with serial := 5} recorded &&
  !Contracts.review use {expected with before := empty} recorded &&
  !Contracts.review use {expected with lookup := fun k => if k = key 2 then none else expected.lookup k} recorded

-- Exercise both results from both substitutions. A missing payment is
-- still detected if the other slot was paid and its value never read.
def doubleBody : Activation.Code :=
  {cmd := seq [one second,one dest,publish [second,dest]]}
def doubled := {catalog [{node 1 with code := doubleBody},
    {node 2 with code := {doubleBody with copy := true}}] with
    types := fun i => if i == 1 then {helper with outputs := helper.outputs ++ helper.outputs}
                      else types i}
def splitResults (rest : Cmd) := {caller rest with
  dest := fun p => if p == [0,0] then first else second}

-- multi
#guard Dispatch.check doubled use args (splitResults (seq [free first,later second])) &&
  !Dispatch.check doubled use args (splitResults (free first)) &&
  !Dispatch.check doubled use args (caller (free dest)) &&
  !Dispatch.check doubled use args (splitResults (seq [free first,free second,touch second]))

def previous (k : Cmd) : Resume.Caller :=
  {caller k with
    entry := empty, saved := Activation.store args.args,
    pending := [⟨origin allocated.1.base,source first⟩]}

-- preexisting
#guard Dispatch.check both use args (previous (seq [free dest,free first])) &&
  !Dispatch.check both use args (previous (free dest)) &&
  !Dispatch.check both use args (previous (free first)) &&
  !Dispatch.check both use args {previous (free first) with dest := fun _ => first}

def fromCaller (body rest : Cmd) (place := first) :=
  let p := plan empty false
  match Witness.run p (fun _ => 0) 64 (beginAt empty {} body) with
  | none => false
  | some r =>
    let atCall : Ledger.Site := ⟨[place],fun _ => dest,rest,64,false⟩
    (Ledger.prepare empty r.log r.last atCall).any fun (x,k) => Dispatch.check both use x k

-- derived
#guard fromCaller (one first) (seq [free first,free dest]) &&
  !fromCaller (one first) (free dest) &&
  !fromCaller (seq [one first,one first]) (seq [free first,free dest]) &&
  !fromCaller (seq [one first,free first]) (free dest) &&
  !fromCaller (one first) (seq [free first,free dest]) second &&
  fromCaller (seq [one first,bind second first]) (seq [free second,free dest]) second &&
  fromCaller (seq [one first,.action (.relocate first 16)]) (seq [free first,free dest]) &&
  !fromCaller (seq [one first,bind second first,.action (.relocate first 16)])
    (seq [free first,free dest]) second

def readInput := {args with args :=
  [{issued allocated.1 42 with window := {allocated.1 with mutable := false}}]}
def writer := {both with types := fun i => if i == 1 then {helper with
    inputs := [⟨"x",("make",7,8),{type := bytes,permission := .writable}⟩]} else types i}

-- permission
#guard Dispatch.check both use readInput release &&
  !Dispatch.check writer use readInput release && Dispatch.check writer use args release

def ticket : Cycle.Ticket := ⟨args.heap,allocated.1,true⟩
-- renewal
#guard Flow.endable ticket.heap ticket.owner &&
  Flow.endable (Cycle.rotate ticket).heap (Cycle.rotate ticket).owner &&
  !Flow.endable (Cycle.rotate ticket).heap ticket.owner &&
  !Flow.endable (Cycle.close ticket).heap ticket.owner

end Practical.Calls.Boundary

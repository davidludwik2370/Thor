import P3GeneralSourceArgumentStage
import P3GeneralSourceValueParameterCases

namespace Production.Standard.General.Source.Raw.Tests.ArgumentStageCases
open PartC RequestTests ProbeRunCases ValueParameterCases
open Sequence.Fold Compile
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

-- Observe the judgment at a written operand, under the physical
-- request and actual parameters of its enclosing procedure.
def subject (src expr : String) (flags : List String := []) (action := "build")
    (params := "") : Option (Body.Context × Lexical × ThorFrontParse.Tree) := do
  let (s,cmd) ← DependentRequestCases.loaded (input (src ++ "\nclient::proc(" ++ params ++
    "){r:=" ++ expr ++ "}") "" action flags)
  let a := Question.answers (← Question.solve s)
  let k := (← Raw.resolve s a ⟨("/p/main.thor",0,0),"client",none,[]⟩).site
  let d ← declared s a k
  let h ← Types.signature s a k
  let (_,body) ← d.routine
  let [decl] := children body | none
  let [rhs] ← group decl "values" | none
  let frame ← procedureFrame d.unit d.value
  let inputs := h.inputs.map fun f => ((f.binder,h.key.2),f.param.type)
  let env := {outermost s a with frames := [frame], types := inputs, definitions := formals s a k inputs}
  return (⟨s,a,cmd,d.unit,h⟩,env,rhs)

-- An observation continuation. After selection, check the chosen
-- implementation and run that one operand as a separate measurement.
-- Its last answer is the result of the call, not a staging demand.
def measure (c : Body.Context) (term : Operand) (saved : Saved) : Script :=
  match term with
  | .call d args =>
    match Initial.graph c.src c.answers c.cmd term.targets with
    | none => .gap
    | some rs =>
      let j : Compile.Request := ⟨c.head.key,[],none,.invoke d,args⟩
      match application rs saved j with
      | none => .gap
      | some q =>
        .request j.site (Flow.work q) fun _ _ =>
          .finish (.executable ⟨.direct (helper rs saved j),⟨[],[],[],[]⟩⟩)
  | _ => .gap

def run (text : String) (src := fallback) (flags : List String := []) (action := "build") :
    Option (List (List Value)) := do
  let (c,env,t) ← subject src text flags action
  let script := Arguments.resolve c env t [] false (measure c)
  let out ← script.sample 800 [] []
  let .executable _ := out.leaf | none
  guard out.log.isEmpty
  return out.calls.map Prod.snd

#guard run "pick(#run pick(42))" == Jobs.expected [1,1]
#guard run "pick(1+(#run pick(42)))" == Jobs.expected [1,1]
#guard run "pick(twice(21))" == Jobs.expected [42,1]
#guard run "pick(plus(41))" == Jobs.expected [2]
#guard run "pick(N=twice(21))" == Jobs.expected [42,1]
#guard run "tag(#run tag(42))" ValueParameterCases.one == Jobs.expected [42,42]
#guard run "pick(#runtime twice(21))" == Jobs.expected [2]
#guard run "pick(twice(21))" fallback ["-debug"] == Jobs.expected [2]
#guard run "pick(twice(21))" fallback Jobs.required == Jobs.expected [2]
#guard run "pick(plus(41))" fallback Jobs.aggressive == Jobs.expected [42,1]
#guard run "pick(#runtime twice(21))" fallback Jobs.over == Jobs.expected [42,1]
#guard run "pick(twice(21)+0)" == Jobs.expected [42,1]
#guard run "pick(twice(plus(20)))" == Jobs.expected [2]
#guard run "pick(twice(#run plus(20)))" == Jobs.expected [21,42,1]
#guard run "pick(#run twice(plus(20)))" == Jobs.expected [42,1]
#guard run "pick(plus(#run twice(20)))" == Jobs.expected [40,2]
#guard run "pick(#run plus(41))" fallback [] "run" == Jobs.expected [42,1]
#guard run "pick(#run plus(41))" fallback [] "vet" == Jobs.expected [42,1]
#guard run "tag(#run plus(40)+1)" ValueParameterCases.one == Jobs.expected [41,42]
#guard (run "tag(plus(41))" ValueParameterCases.one).isNone
#guard (run "tag(#runtime twice(21))" ValueParameterCases.one).isNone
#guard (run "tag(#run missing(42))" ValueParameterCases.one).isNone
#guard (run "tag(#run plus(false))" ValueParameterCases.one).isNone
#guard (run "f(#run plus(0))" ValueParameterCases.conditional).isNone

-- A runtime parameter is still a read of the caller's slot after
-- overload selection. An explicit host call cannot capture this slot.
def kept (expr : String) : Bool := Id.run do
  let some (c,env,t) := subject fallback expr [] "build" "n:int" | return false
  let some d := Raw.resolve c.src c.answers ⟨("/p/main.thor",0,0),"b",none,[]⟩ | return false
  let some param := c.head.inputs.head? | return false
  let script := Arguments.resolve c env t [] false fun term saved =>
    match term with
    | .call target [.call _ [.input k _]] =>
      if target.head.key == (d.site,[]) && k == (param.binder,c.head.key.2) && saved.isEmpty then
        .finish (.executable ⟨.direct (helper (s:=c.src) (cmd:=c.cmd) [] saved
          ⟨c.head.key,[],none,.invoke target,[]⟩),⟨[],[],[],[]⟩⟩)
      else .gap
    | _ => .gap
  return match script with
    | .finish (.executable _) => true
    | _ => false

#guard kept "pick(twice(n))"
#guard kept "pick(plus(n))"
#guard !kept "pick(#run twice(n))"
#guard !kept "pick(N=twice(n))"
#guard !kept "pick(twice(3))"

def mix := "mix::proc($X:int,$Y:int)->int{return X*10+Y}\n"
#guard run "mix(#run plus(3),twice(1))" mix == Jobs.expected [4,2,42]
#guard run "mix(Y=twice(1),X=#run plus(3))" mix == Jobs.expected [2,4,42]
#guard run "mix(twice(2),twice(2))" mix == Jobs.expected [4,4,44]
#guard (run "mix(twice(2),plus(1))" mix).isNone
#guard run "mix(4,twice(1))" mix == Jobs.expected [2,42]
#guard run "mix(twice(2),2)" mix == Jobs.expected [4,42]
#guard run "mix(twice(2),plus(1))" mix Jobs.aggressive == Jobs.expected [4,2,42]

def gated := fallback.replace "int{return 1}" "int where N>1{return 1}"
#guard run "pick(#run plus(0))" gated == Jobs.expected [1,2]
#guard run "pick(#run plus(1))" gated == Jobs.expected [2,1]
#guard run "pick(#run plus(0))" (gated.replace "{a,b}" "{b,a}") == Jobs.expected [1,2]
#guard run "pick(#run plus(1))" (gated.replace "{a,b}" "{b,a}") == Jobs.expected [2,1]
#guard (run "pick(#run plus(1))" (gated.replace "N>1" "unknown(N)")).isNone
#guard (run "pick(#run plus(1))" (gated.replace "return 1" "return false")).isNone

-- Body placement sees the original declaration references even
-- when the runtime arguments have disappeared. A conflicting
-- expected result cannot change the winning overload.
def placed (expr : String) (count : Nat) (want := "int") : Option (List (List Value)) := do
  let (c,env,t) ← subject fallback expr
  let script := Arguments.place c env t [] false [(.native want,.value)] [] fun piece saved =>
    match piece.uses with
    | [u] =>
      match u.operand with
      | .call d _ =>
        if d.headerNotes.length == count && d.headerNotes.all (·.request.isSome) then
          measure c u.operand saved
        else .gap
      | _ => .gap
    | _ => .gap
  let out ← script.sample 800 [] []
  let .executable _ := out.leaf | none
  return out.calls.map Prod.snd

#guard placed "pick(#run pick(42))" 1 == Jobs.expected [1,1]
#guard placed "pick(twice(#run plus(20)))" 2 == Jobs.expected [21,42,1]
#guard placed "pick(plus(41))" 0 == Jobs.expected [2]
#guard placed "pick(42)" 0 == Jobs.expected [1]
#guard (placed "pick(#run pick(42))" 0).isNone
#guard (placed "pick(#run pick(42))" 1 "bool").isNone

-- Compose two judgments. The inner receipt must not be demanded
-- twice. A retained call can in turn be used by a waiting parent.
def nested (flags : List String) : Option (List (List Value)) := do
  let (c,env,t) ← subject fallback "pick(pick(#run pick(42)))" flags
  let [node] ← group t "args" | none
  let script := Arguments.resolve c env node [] false fun x saved =>
    Arguments.after c env t [(node,some x)] [] false saved (measure c)
  let out ← script.sample 800 [] []
  let .executable _ := out.leaf | none
  return out.calls.map Prod.snd

#guard nested [] == Jobs.expected [1,2]
#guard nested Jobs.required == Jobs.expected [1,2]
-- The model statically selects the single eligible ordinary
-- declaration in both rounds. The local compiler keeps the middle
-- group call at runtime here. This is a model prediction only.
#guard nested Jobs.aggressive == Jobs.expected [1,1,1]

end Production.Standard.General.Source.Raw.Tests.ArgumentStageCases

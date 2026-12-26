import P3GeneralSourceCheckCases
import P3GeneralSourceWritten

namespace Production.Standard.General.Source.Raw.Tests.WrittenCases
open Sequence.Fold Check
open PartC (Site)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def forms (src : String) : Option (List (Option Contracts.Annotation)) := do
  let s ← exampleOf (src ++ "\nmain::proc(){}")
  let a := Question.answers (← Question.solve s)
  let ms ← entries s a cmd
  ms.mapM Written.declaredAt

def first (src : String) : Option (Option Contracts.Annotation) := do
  let [cs,none] ← forms src | none
  pure cs

def actions (src : String) := do
  let cs ← (first src).join
  return cs.map fun (c : Contracts.Clause) => (c.names,c.atClause.2,c.test.map fun (x : Contracts.Condition) => (x.name,x.positive))

def body := " work::proc(xs:[]int){}"
def read := "@(contract={.read(xs)})"
def condition := "@(contract={.consume(xs) if !ok}) work::proc(xs:[]int)->(ok:bool){return false}"

#guard actions (read ++ body) ==
  some [(["xs"], (25, 34), none)]
#guard actions condition ==
  some [(["xs"], (25, 44), some ("ok", false))]
#guard actions ("@(unused, contract={.read(xs)}, no_alloc)" ++ body) ==
  some [(["xs"], (33, 42), none)]
#guard actions ("@private\n" ++ read ++ body) ==
  some [(["xs"], (34, 43), none)]
#guard actions ("@(contract={.read(xs),.return_view(xs)})" ++ " work::proc(xs:[]int)->[]int{return xs}") ==
  some [(["xs"], (25, 34), none), (["xs"], (35, 51), none)]
#guard actions ("@(contract={.read(xs)}) work::proc(xs:$T){}") ==
  some [(["xs"], (25, 34), none)]
#guard actions ("@(contract={.read(xs),})" ++ body) ==
  some [(["xs"], (25, 34), none)]
#guard actions ("@(contract={.read(xs.a),.read(xs.b)})" ++ body) ==
  some [(["xs.a"], (25, 36), none), (["xs.b"], (37, 48), none)]
#guard actions ("@(contract={.consume(xs),.return_owned})" ++ body) ==
  some [(["xs"], (25, 37), none), ([], (38, 51), none)]
#guard actions ("@(contract={.take(xs) if ok,.owns(dst,xs) if ok})" ++ body) ==
  some [(["xs"], (25, 40), some ("ok", true)), (["dst", "xs"], (41, 60), some ("ok", true))]
#guard actions ("@(contract={.read(nums)})" ++ body) ==
  some [(["nums"], (25, 36), none)]
#guard (forms ("when false {" ++ read ++ body ++ "}")) == some [none]
#guard (forms (read ++ "\n" ++ read ++ body)).isNone
#guard actions ("@(contract={.read(xs)}) work::proc(#ro xs:[]int){}") ==
  some [(["xs"], (25, 34), none)]

-- Check signature-dependent resolution independently of body validation.
def flat (src : String) : Option Contracts.Summary := do
  let s ← exampleOf (src ++ "\nmain::proc(){}")
  let a := Question.answers (← Question.solve s)
  let [m,_] ← entries s a cmd | none
  let some cs ← Written.declaredAt m | none
  let r ← m.code
  let h := r.proc.head
  let [f] := h.inputs | none
  guard (!h.pureFn && f.param.type == .slice (.native "int") &&
    (h.outputs.isEmpty || (Incoming.Ports.flag h).isSome))
  Contracts.resolve ⟨[⟨f.name,f.binder,.flat⟩],[],Incoming.Ports.flag h⟩ cs

#guard (flat (read ++ body)).isSome
#guard (flat condition).isSome
#guard (flat ("@(contract={.read(nums)})" ++ body)).isNone
#guard (flat (condition.replace "if !ok" "if other")).isNone
#guard (flat (condition.replace "if !ok" "if ok")).isSome
#guard (flat (condition.replace "consume" "read")).isNone
#guard (flat ("@(contract={.read(xs),.consume(xs)})" ++ body)).isNone
#guard (flat ("@(contract={.read(xs.a)})" ++ body)).isNone
#guard (flat ("@(contract={.return_owned})" ++ body)).isNone
#guard (first body) == some none
#guard (first ("@(private)" ++ body)) == some none
#guard (first ("@(contract={.bogus(xs)})" ++ body)).isNone
#guard (first ("@(contract={})" ++ body)).isNone
#guard (first ("@(contract={.read()})" ++ body)).isNone
#guard (first ("@(contract={.read(xs)},contract={.read(xs)})" ++ body)).isNone

#guard ((flat (read ++ body)).map fun v => v.demands.map (·.clause.kind)) == some [.read]
#guard ((flat condition).map fun v => v.demands.map (·.clause.kind)) == some [.consume]
#guard (((first ("@(contract={.take(xs) if ok,.owns(dst,xs) if ok})" ++ body)).join).map
  fun cs => cs.map (·.kind)) == some [.take,.owns]

-- Check the relation itself, including the actual input binder.
open Incoming.Ports in
theorem readPort {s : Universe} {c : Argv.Command} (a : Catalog.Answers)
    (m : Member s c) (r : Body.Routine s c) (loc : Site)
    (one : m.code = some r)
    (signature : r.proc.head =
      ⟨(m.key,[]),false,"odin",[⟨"xs",loc,⟨.slice (.native "int"),.inferred,none,false⟩⟩],[]⟩)
    (p : Site) (source : Written.declaredAt m = some (some [⟨.read,["xs"],none,p⟩])) :
    Written.Formed a m r ⟨[⟨"xs",loc,.flat⟩],[],none⟩ [⟨.read,["xs"],none,p⟩]
      ⟨[⟨⟨"xs",loc,.flat⟩,⟨.read,["xs"],none,p⟩,none⟩],[]⟩ := by
  refine ⟨by simp [allRows,one],by rw [signature],source,?_,?_⟩
  · rw [signature]
    refine ⟨rfl,rfl,?_,.nil⟩
    exact .cons (p := ⟨"xs",loc,.slice (.native "int")⟩) (xs := [("",.flat)]) (ys := [])
      (.flat .scalar) (fun _ _ => .inr (by change "xs" ≠ "" ∧ "xs" ≠ "_"; decide)) .nil
  · simp [Contracts.resolve,Contracts.demand,Contracts.lookup,Contracts.Kind.fits,Contracts.Kind.input,
      Contracts.targetWrite,Contracts.covers,guard]

end Production.Standard.General.Source.Raw.Tests.WrittenCases

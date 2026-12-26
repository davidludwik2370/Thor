import P3InstanceTests

namespace Production.Standard.Packages.Polymorphic
open PartC Flow
open RequestTests (host)
open Production.Standard.Packages.Tests (substitute)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 25000000

-- A recursive self-call does not introduce another specialization.
-- Type aliases and file-local imports never become nominal record types.
example : graph.code.map Prod.fst =
    ["choose","mark","main","models.pick(bool,models.Reading,models.Reading)",
     "models.repeat_value(models.Reading,int)","models.pick(bool,bool,bool)",
     "models.pick(bool,int,int)","models.repeat_value(int,int)"] := by decide +kernel
example : graph.runtime.abi.types =
    [⟨"models.Reading",16,8,[("ready",0,"bool"),("amount",8,"int")]⟩,
     ⟨"models.Pair",32,8,[("first",0,"models.Reading"),("second",16,"models.Reading")]⟩] :=
  by decide +kernel
example : graph.runtime.abi.reflection =
    [("models.Amount","int"),("models.Reading","models.Reading"),("models.Pair","models.Pair"),
     ("Result","models.Reading"),("models.pick","T"),("models.repeat_value","T")] := by decide +kernel

def changed (src := raw) (second := helper) (models := data) :=
  probe (disk src second models) host (request .build src second) 3

def evaluate (project : Option Program) : Option Answer := do
  let prog ← project
  guard (prog.code.all (·.2.errors.isEmpty))
  let done ← Stage.replay 160 (Stage.schedule prog.code)
  let q ← Flow.enter (prog.prepared done.code).machine (initial [] [])
  Flow.finish 260 q

def shown (ns : List (BitVec 64)) : Option Answer :=
  some ⟨ns.map Blocks.newline,.returned [],Literal.initial⟩

example : evaluate (some graph) = shown [2,3,2] := by decide +kernel
example : evaluate (changed (substitute raw "false, mark" "true, mark")) = shown [2,3,3] :=
  by decide +kernel
example : evaluate (changed (substitute raw "pick(false" "pick(true")) = shown [2,3,5] :=
  by decide +kernel
example : evaluate (changed (models := substitute data "if use_first" "if !use_first")) =
    shown [2,3,3] := by decide +kernel
example : evaluate (changed (substitute raw "true, mark(2)" "ready = true")) =
    shown [3,0] := by decide +kernel

-- Failed recognition delegates to the remaining rules. No fabricated
-- type, no fabricated field, no runtime acceptance of unchecked code.
def delegated (p : Option Program) := p.isNone
example : delegated (changed (substitute raw "amount, 5" "amount, true")) := by decide +kernel
example : delegated (changed (substitute raw "first =" "second =")) := by decide +kernel
example : delegated (changed (substitute raw "first =" "missing =")) := by decide +kernel
example : delegated (changed (substitute raw "true, mark" "ready = true, mark")) := by decide +kernel
example : delegated (changed (substitute raw "selected.amount" "selected.unknown")) := by decide +kernel
example : delegated (changed (second := substitute helper "lib.pick" "models.pick")) := by decide +kernel
example : delegated (changed (models := substitute data "times - 1" "false")) := by decide +kernel
example : delegated (changed (models := substitute data "amount: Amount" "amount: Reading")) :=
  by decide +kernel
example : delegated (changed (models := substitute data "Amount :: int" "Amount :: Other\nOther :: Amount")) :=
  by decide +kernel
example : delegated (changed (models := data ++ "\nuntested :: fn(v: $Z) -> Z { v }\n")) :=
  by decide +kernel
example : delegated (changed
    (second := substitute helper "pair.second" "lib.Other{false,1}")
    (models := data ++ "\nOther :: struct { ready: bool, amount: Amount }\n")) := by decide +kernel

def invoke (key : String) (args : List Value) : Option Answer := do
  let q ← Flow.enter graph.runtime.machine (.invoke key args Literal.initial)
  Flow.finish 200 q
def reading (b : Nat) (n : BitVec 64) : Value :=
  ⟨"models.Reading",b::List.replicate 7 0 ++ (Pilot.encode n).bits,[]⟩
def pair (a b : Value) : Value := ⟨"models.Pair",a.bits ++ b.bits,[]⟩
def returned (v : Value) : Option Answer := some ⟨[],.returned [v],Literal.initial⟩
example : invoke "choose" [pair (reading 0 15) (reading 1 17)] = returned (reading 1 17) :=
  by decide +kernel
example : invoke "choose" [pair (reading 1 15) (reading 0 17)] = returned (reading 1 15) :=
  by decide +kernel
-- Malformed bool in the unselected field still violates the call contract.
example : invoke "choose" [pair (reading 1 15) (reading 2 17)] = none := by decide +kernel
example : invoke "models.repeat_value" [reading 1 23,Pilot.encode 2] = returned (reading 1 23) :=
  by decide +kernel
example : invoke "models.repeat_value" [Pilot.encode 31,Pilot.encode 4] = returned (Pilot.encode 31) :=
  by decide +kernel
example : invoke "models.repeat_value" [reading 1 23] = none := by decide +kernel
example : invoke "models.repeat_value" [⟨"models.Reading",[1],[]⟩,Pilot.encode 2] = none :=
  by decide +kernel
example : invoke "models.repeat_value" [{reading 1 23 with ty := "Result"},Pilot.encode 2] = none :=
  by decide +kernel
example : invoke "models.repeat_value(int,int)" [Pilot.encode 31,Pilot.encode 4] = none :=
  by decide +kernel

end Production.Standard.Packages.Polymorphic

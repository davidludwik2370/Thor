import P3GeneralFoldRoute

namespace Production.Standard.General.Source.Sequence.Fold
open PartC Application Application.Callable
set_option autoImplicit false

-- One declaration, with a default on b, a locked implicit spelling of
-- a and a value from an enclosing specialization.
def point (i : Nat) : Site := ("sample.thor",i,i+1)
def number (n : Nat) : Value := ⟨"u8",[n],[]⟩
def target : Header :=
  ⟨(point 2,[("#up.limit",number 12)]),true,"odin",
    [⟨"a",point 4,⟨.native "u8",.inferred,none,false⟩⟩,
     ⟨"b",point 5,⟨.native "u8",.inferred,none,false⟩⟩,
     ⟨"c",point 6,⟨.native "u8",.inferred,none,false⟩⟩,
     ⟨"label",point 7,⟨.native "string",.inferred,some (true,.argument 0),false⟩⟩],
     [⟨.native "u8",none⟩]⟩

def exampleDecl : Declaration := {original := target, defaults := [(point 5,number 7)]}

def named : Invocation :=
  ⟨"choose",[⟨some "c","3",[some (number 3)]⟩,⟨some "a","1 + 1",[some (number 2)]⟩]⟩

def delivered (d : Declaration) (i : Invocation) :=
  (prepare d i).bind fun f => arrange f (point 10) d.runtime

-- A losing candidate cannot claim a fallback for a required parameter.
-- Reject it during preparation even if another slot has a default.
-- An explicit, runtime-unknown actual still occupies its own slot.
theorem beforeScoring :
    (prepare exampleDecl named).isSome = true ∧
    prepare {exampleDecl with defaults := []} named = none ∧
    prepare {exampleDecl with defaults := [(point 6,number 7)]} named = none ∧
    (prepare {exampleDecl with defaults := []}
      {named with args := named.args ++ [⟨some "b","read()",[none]⟩]}).isSome = true :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem placedNamed :
    supplies exampleDecl named (point 10)
      ⟨Literal.initial,[some (number 2),some (number 7),some (number 3),
        some (Calls.Capture.stringValue "1 + 1")],[some (number 12)]⟩ := by
  exact ⟨⟨"choose(c = 3, a = 1 + 1)",[(2,"3"),(0,"1 + 1")],4,
    [⟨[2],[some (number 3)]⟩,⟨[0],[some (number 2)]⟩],exampleDecl.defaults⟩,rfl,rfl,rfl⟩

-- An unknown written argument is distinct from an absent one.
theorem noDefaultOnUnknown :
    delivered exampleDecl ⟨"choose",[⟨none,"2",[some (number 2)]⟩,⟨none,"x",[none]⟩,
      ⟨none,"3",[some (number 3)]⟩]⟩ =
    some [some (number 2),none,some (number 3),some (Calls.Capture.stringValue "2")] := rfl

def reflected (i : Nat) (name : String) (what : Calls.Capture) : Linking.Formal Ground :=
  ⟨name,point i,⟨.native "string",.inferred,some (true,what),false⟩⟩

def multiple : Declaration :=
  {original := {target with inputs := target.inputs ++
    [reflected 8 "second" (.argument 1),reflected 9 "third" (.argument 2)]}}

-- A single evaluation delivers two values. Reflection indexes the
-- written arguments independently of the result list.
theorem grouped :
    delivered multiple ⟨"show",[⟨none,"pair()",[some (number 1),some (number 2)]⟩,
      ⟨none,"8",[some (number 8)]⟩]⟩ =
    some [some (number 1),some (number 2),some (number 8),
      some (Calls.Capture.stringValue "pair()"),some (Calls.Capture.stringValue "8"),
      some (Calls.Capture.stringValue "")] := rfl

theorem invalidSlots :
    delivered exampleDecl {named with args := named.args ++ [⟨some "label","text",[none]⟩]} = none ∧
    delivered exampleDecl {named with args := named.args ++ named.args} = none ∧
    delivered {exampleDecl with defaults := []} named = none ∧
    delivered exampleDecl {named with args := named.args ++ [⟨none,"4",[some (number 4)]⟩]} = none ∧
    delivered exampleDecl {named with args := named.args ++ [⟨some "d","4",[none]⟩]} = none ∧
    delivered exampleDecl ⟨"choose",[⟨none,"bad()",[]⟩]⟩ = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unknownOuter (args) : ¬supplies exampleDecl named (point 10) ⟨Literal.initial,args,[]⟩ := by
  rintro ⟨_,_,_,env⟩
  change [] = [some (number 12)] at env
  contradiction

-- The specialization key has bound N. It occupies its original source
-- position for reflection, but the runtime input list starts at x.
def stagedCall : Declaration :=
  {original := {target with key := (point 20,[("N",number 3)]),inputs :=
    [⟨"N",point 21,⟨.native "u8",.inferred,none,false⟩⟩,
     ⟨"x",point 22,⟨.native "u8",.inferred,none,false⟩⟩,
     reflected 23 "nText" (.argument 0),reflected 24 "xText" (.argument 1),
     reflected 25 "whole" .call]},erased := ["N"]}

def actuals : Invocation :=
  ⟨"pick",[⟨none,"1 + 2",[some (number 3)]⟩,⟨none,"4 + 5",[some (number 9)]⟩]⟩

theorem beforeErasure :
    delivered stagedCall actuals =
      some [some (number 9),some (Calls.Capture.stringValue "1 + 2"),
        some (Calls.Capture.stringValue "4 + 5"),some (Calls.Capture.stringValue "pick(1 + 2, 4 + 5)")] ∧
    delivered stagedCall ⟨"alias",[⟨some "x","4 + 5",[some (number 9)]⟩,
        ⟨some "N","1 + 2",[some (number 3)]⟩]⟩ =
      some [some (number 9),some (Calls.Capture.stringValue "1 + 2"),
        some (Calls.Capture.stringValue "4 + 5"),
        some (Calls.Capture.stringValue "alias(x = 4 + 5, N = 1 + 2)")] := ⟨rfl,rfl⟩

theorem mismatch :
    delivered stagedCall ⟨"pick",[⟨none,"4",[some (number 4)]⟩,⟨none,"2",[some (number 2)]⟩]⟩ = none ∧
    delivered stagedCall ⟨"pick",[⟨some "x","2",[some (number 2)]⟩]⟩ = none ∧
    delivered {stagedCall with defaults := [(point 21, number 3)]}
      ⟨"pick",[⟨some "x","2",[some (number 2)]⟩]⟩ =
      some [some (number 2),some (Calls.Capture.stringValue ""),some (Calls.Capture.stringValue "2"),
        some (Calls.Capture.stringValue "pick(x = 2)")] := ⟨rfl,rfl,rfl⟩

theorem separateBlanks :
    delivered { original := {target with inputs :=
      [⟨"_",point 4,⟨.native "u8",.inferred,none,false⟩⟩,⟨"_",point 5,⟨.native "u8",.inferred,none,false⟩⟩]}}
      actuals = some [some (number 3),some (number 9)] := rfl

def callbackType (what : Option (Bool × Calls.Capture)) : Signature Ground :=
  ⟨false,"odin",[⟨.native "u8",.inferred,none,false⟩,⟨.native "string",.inferred,what,false⟩],[]⟩

theorem callbackDefaults :
    let ordinary := callbackType none
    let suggested := callbackType (some (false,.argument 0))
    let required := callbackType (some (true,.argument 0))
    ordinary.Accepts suggested ∧ suggested.Accepts ordinary ∧
      ¬ordinary.Accepts required ∧ ¬required.Accepts suggested ∧
      ¬required.Accepts (callbackType (some (true,.call))) := by
  simp [callbackType,Signature.Accepts,Parameter.contract,Option.filter]

-- The caller's argument list cannot legalize an ill-formed declaration.
-- Test the same named call and the same values under each interface.
theorem interfacePolicy :
    delivered {exampleDecl with externalOrEntry := true} named = none ∧
    delivered {exampleDecl with original := {target with convention := "c"}} named = none ∧
    delivered {exampleDecl with original := {target with convention := "contextless"}} named =
      delivered exampleDecl named ∧
    delivered {exampleDecl with
      original := {target with inputs :=
        target.inputs ++ [⟨"after",point 13,⟨.native "u8",.inferred,none,false⟩⟩]},
      defaults := exampleDecl.defaults ++ [(point 13,number 1)]} named = none ∧
    delivered {exampleDecl with
      original := {target with inputs := (target.inputs.take 3) ++ [reflected 12 "_" .call]}} named = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- Two distinct enclosing specializations implement the same interface.
-- Reassigning the target changes only the inherited capture. The
-- interface still supplies b = 7 and the spelling of the first actual.
def implementation (n : Nat) : Callee :=
  (point 90,[("#up.limit",number n),("K",number 4)])

theorem rebinding :
    let args := [some (number 2),some (number 7),some (number 3),
      some (Calls.Capture.stringValue "1 + 1")]
    let routed := fun n => pack exampleDecl named (point 10) Literal.initial (implementation n)
    routed 8 = some ⟨Literal.initial,args,[some (number 8)]⟩ ∧
    routed 9 = some ⟨Literal.initial,args,[some (number 9)]⟩ ∧
    ¬supplies exampleDecl named (point 10) ⟨Literal.initial,args,[some (number 12)]⟩
      (implementation 9) ∧
    pack {exampleDecl with defaults := []} named (point 10) Literal.initial
      (implementation 9) = none := by
  refine ⟨rfl,rfl,?_,rfl⟩
  rintro ⟨_,_,_,env⟩
  change [some (number 12)] = [some (number 9)] at env
  have bad := congrArg (fun xs => (xs.head?.join.map Value.bits)) env
  contradiction

theorem captureAfterErasure :
    pack stagedCall actuals (point 10) Literal.initial (implementation 8) =
      some ⟨Literal.initial,[some (number 9),some (Calls.Capture.stringValue "1 + 2"),
        some (Calls.Capture.stringValue "4 + 5"),
        some (Calls.Capture.stringValue "pick(1 + 2, 4 + 5)")],[some (number 8)]⟩ := rfl

end Production.Standard.General.Source.Sequence.Fold



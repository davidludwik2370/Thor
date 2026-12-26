import P3GeneralFoldRanks

namespace Production.Standard.General.Source.Sequence.Fold.Variadic.Tests
open PartC (Value)
open Inference Ranking
set_option autoImplicit false
set_option maxRecDepth 6000

def num (n : Nat) : Value := ⟨"int",[n],[]⟩
def pack : Pack := fun vs => some ⟨"slice",vs.flatMap (·.bits),[]⟩
def ty := Ground.native "int"
def args : Invocation := ⟨"sum",[
  ⟨none,"pair()",[some (num 2),some (num 4)]⟩,
  ⟨none,"8",[some (num 8)]⟩,⟨some "scale","3",[some (num 3)]⟩]⟩
def raw : Raw := [[.typed ty,.typed ty],[.constant ty],[.constant ty]]
def scheme : Scheme := { implicitTypes := [], defaults := [], rest := some 1 }

theorem crosses :
    project args raw scheme.rest false pack =
      some ⟨⟨"sum",[⟨none,"pair()",[some (num 2),pack [num 4,num 8]]⟩,
        ⟨some "scale","3",[some (num 3)]⟩]⟩,
        [[.typed ty,.typed (.slice ty)],[.constant ty]],2⟩ ∧
    project args raw none false pack = some ⟨args,raw,0⟩ := ⟨rfl,rfl⟩

theorem shape :
    project args raw (some 1) true pack = none ∧
    project args raw none true pack = none ∧
    project args (raw.drop 1) scheme.rest false pack = none ∧
    project args [[.typed ty],[.typed ty],[.typed ty]] scheme.rest false pack = none :=
  ⟨rfl,rfl,rfl,rfl⟩

def rest : Scheme := { scheme with rest := some 0 }
def slice (label : Option String) : Invocation :=
  ⟨"sum",[⟨label,"data",[pack [num 3,num 4]]⟩]⟩
def hints : Raw := [[.typed (.slice ty)]]

theorem descriptors :
    project (slice none) hints rest.rest true (fun _ => none) =
      some ⟨slice none,hints,1⟩ ∧
    project (slice (some "nums")) hints rest.rest false (fun _ => none) =
      some ⟨slice (some "nums"),hints,0⟩ ∧
    project ⟨"sum",[]⟩ [] rest.rest false pack = some ⟨⟨"sum",[]⟩,[],0⟩ ∧
    project ⟨"sum",[⟨none,"a",[none]⟩,⟨none,"b",[some (num 2)]⟩]⟩
      [[.typed ty],[.typed ty]] rest.rest false pack =
        some ⟨⟨"sum",[⟨none,"a",[none]⟩]⟩,hints,2⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem roles :
    role rest ⟨slice none,hints,1⟩ 0 "nums" = .elements 1 ∧
    role rest ⟨slice (some "nums"),hints,0⟩ 0 "nums" = .named ∧
    role rest ⟨⟨"sum",[]⟩,[],0⟩ 0 "nums" = .empty ∧
    role scheme ⟨args,raw,2⟩ 0 "first" = .fixed := ⟨rfl,rfl,rfl,rfl⟩

theorem wrongGrade :
    let a := some (Inference.Operand.typed (.slice ty))
    Grade.fits a (.slice ty) false (.elements 2) (.variadic [0,1]) ∧
    ¬Grade.fits a (.slice ty) false (.elements 2) (.variadic [0]) ∧
    ¬Grade.fits a (.slice ty) false (.elements 2) (.actual 0) ∧
    ¬Grade.fits a (.slice ty) false .named (.variadic [0]) ∧
    ¬Grade.fits none (.slice ty) false .empty (.fallback 0) := by
  simp [Grade.fits]

open Application
def point (i : Nat) : PartC.Site := ("v.thor",i,i+1)

def decl : Declaration :=
  { original := ⟨(point 0,[]),true,"odin",
      [⟨"nums",point 1,⟨.slice ty,.inferred,none,true⟩⟩,
       ⟨"text",point 2,⟨.native "string",.inferred,some (true,.call),false⟩⟩],[]⟩,
    defaults := [(point 1,⟨"nil",[],[]⟩)] }

theorem routed :
    let src : Invocation := ⟨"sum", [⟨none,"2",[some (num 2)]⟩,⟨none,"4",[some (num 4)]⟩]⟩
    ∃ v, project src [[.typed ty],[.typed ty]] rest.rest false pack = some v ∧
      supplies decl src v (point 3)
        ⟨Literal.initial,[pack [num 2,num 4],some (Calls.Capture.stringValue "sum(2, 4)")],[]⟩ := by
  exact ⟨⟨⟨"sum",[⟨none,"2",[pack [num 2,num 4]]⟩]⟩,hints,2⟩,rfl,
    ⟨"sum(2)",[(0,"2")],2,[⟨[0],[pack [num 2,num 4]]⟩],decl.defaults⟩,rfl,rfl,rfl⟩

theorem omitted :
    let src : Invocation := ⟨"sum",[]⟩
    supplies decl src ⟨src,[],0⟩ (point 3)
      ⟨Literal.initial,[some ⟨"nil",[],[]⟩,some (Calls.Capture.stringValue "sum()")],[]⟩ := by
  exact ⟨⟨"sum()",[],2,[],decl.defaults⟩,rfl,rfl,rfl⟩

-- The same literal receives its own representation and score from
-- each candidate. Keep the syntax, including the name of a named rest.
def numberAt : NativeCheck
  | .native "int" => some ⟨.constant ty,1,some (num 4),some (num 4)⟩
  | .native "u8" => some ⟨.constant ty,2,some (num 4),some ⟨"u8",[4],[]⟩⟩
  | _ => none

def literal : Invocation := ⟨"sum",[⟨none,"4",[some (num 4)]⟩]⟩

def narrow : Declaration := {decl with original := {decl.original with inputs :=
    [⟨"nums",point 1,⟨.slice (.native "u8"),.inferred,none,true⟩⟩]}}

theorem twoCandidates :
    Ranking.convert decl rest false [.variadic [1]] literal [[numberAt]] =
      some (literal,[[.constant ty]]) ∧
    Ranking.convert narrow rest false [.variadic [2]] literal [[numberAt]] =
      some (⟨"sum",[⟨none,"4",[some ⟨"u8",[4],[]⟩]⟩]⟩,[[.constant ty]]) ∧
    Ranking.convert narrow rest false [.variadic [1]] literal [[numberAt]] = none ∧
    Ranking.convert decl rest false [.variadic [2]] literal [[numberAt]] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem wholeOrPart :
    Ranking.destination decl rest true [.variadic [0]] none 0 = some (.slice ty,0) ∧
    Ranking.destination decl rest false [.actual 0] (some "nums") 1 = some (.slice ty,0) ∧
    Ranking.destination decl rest false [.variadic [0,2]] none 1 = some (ty,2) ∧
    Ranking.destination decl rest false [.variadic [0,2]] none 2 = none ∧
    Ranking.destination decl rest false [.emptyRest] none 0 = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem badConversion :
    Ranking.convert decl rest false [.variadic [1]] literal [] = none ∧
    Ranking.convert decl rest false [.variadic [1]] literal [[numberAt,numberAt]] = none ∧
    Ranking.convert decl rest false [.variadic [1]] literal [[fun _ => none]] = none ∧
    Ranking.convert decl rest false [.variadic [0]] literal
      [[fun _ => some ⟨.typed ty,0,some (num 4),some (num 5)⟩]] = none ∧
    Ranking.convert decl rest false [.variadic [1]]
      ⟨"sum",[⟨none,"x",[none]⟩]⟩ [[numberAt]] = none :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def combined : Declaration := {original := ⟨(point 8,[]),true,"odin",
    [⟨"a",point 9,⟨ty,.inferred,none,false⟩⟩,
     ⟨"tail",point 10,⟨.slice ty,.inferred,none,true⟩⟩,
     ⟨"scale",point 11,⟨ty,.inferred,none,false⟩⟩],[]⟩}

def measured (v : Nat) (cost : Nat) : NativeCheck
  | .native "int" => some ⟨if cost = 0 then .typed ty else .constant ty,cost,some (num v),some (num v)⟩
  | _ => none

theorem mixed :
    Ranking.convert combined scheme false [.actual 0,.variadic [0,1],.actual 1] args
      [[measured 2 0,measured 4 0],[measured 8 1],[measured 3 1]] = some (args,raw) ∧
    Ranking.convert combined scheme false [.actual 0,.variadic [1,0],.actual 1] args
      [[measured 2 0,measured 4 0],[measured 8 1],[measured 3 1]] = none ∧
    Ranking.convert combined scheme false [.actual 0,.variadic [0,1],.actual 0] args
      [[measured 2 0,measured 4 0],[measured 8 1],[measured 3 1]] = none :=
  ⟨rfl,rfl,rfl⟩

-- All the costs and availability bits agree. Neither a conversion
-- for 4 applied to 5 nor swapped rest/named values are admissible.
theorem staleConversion :
    Ranking.convert narrow rest false [.variadic [2]]
      ⟨"sum",[⟨none,"5",[some (num 5)]⟩]⟩ [[numberAt]] = none ∧
    Ranking.convert combined scheme false [.actual 0,.variadic [0,1],.actual 1] args
      [[measured 2 0,measured 4 0],[measured 3 1],[measured 8 1]] = none ∧
    Ranking.convert decl rest false [.variadic [1]] literal
      [[fun _ => some ⟨.constant ty,1,none,some (num 4)⟩]] = none ∧
    Ranking.convert decl rest false [.variadic [1]]
      ⟨"sum",[⟨none,"x",[none]⟩]⟩ [[fun _ => some ⟨.typed ty,1,none,none⟩]] =
      some (⟨"sum",[⟨none,"x",[none]⟩]⟩,[[.typed ty]]) :=
  ⟨rfl,rfl,rfl,rfl⟩

end Production.Standard.General.Source.Sequence.Fold.Variadic.Tests


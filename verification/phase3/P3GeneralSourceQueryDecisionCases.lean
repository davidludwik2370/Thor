import P3GeneralSourceQueryDecision
import P3GeneralSourceQueryInstanceCases
import P3GeneralSourceCommands
import P3GeneralSourceProbeRunCases
import P3GeneralSourceRestCases

namespace Production.Standard.General.Source.Raw.Tests.QueryDecisionCases
open PartC RequestTests ProbeRunCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

-- A passing command example exercises the ordinary observation,
-- including the actual host log and the runtime machine. No fallback
-- source plan can be needed at any point of that execution.
theorem passed {x calls} (ok : Jobs.out x = some calls) :
    ∃ b, (Commands.read host x).map Prod.snd = some (.decided (.valid b)) ∧ b.host [] := by
  unfold Jobs.out at ok
  simp only [Bind.bind,Option.bind_eq_some_iff] at ok
  obtain ⟨out,hit,proof⟩ := ok
  cases eq : out.leaf with
  | invalid => rw [eq] at proof; contradiction
  | executable image =>
    rw [eq] at proof
    simp only [Option.bind_eq_some_iff] at proof
    obtain ⟨_,empty,_⟩ := proof
    have noLog : out.log = [] := by simpa [guard] using empty
    refine ⟨Flow.runtime image.runtime [],?_,rfl⟩
    rw [Commands.concluded (show Compile.trial host x 4 800 = some out from hit)]
    simp [Compile.Sample.decision,eq,noLog]

theorem rejected {x e} (ok : Jobs.error x = some e) :
    (Commands.read host x).map Prod.snd = some (.decided (.invalid e [])) := by
  unfold Jobs.error at ok
  obtain ⟨out,hit,proof⟩ := Option.bind_eq_some_iff.mp ok
  rw [Commands.concluded (show Compile.trial host x 4 800 = some out from hit)]
  cases eq : out.leaf with
  | executable => rw [eq] at proof; contradiction
  | invalid c cs =>
    rw [eq] at proof
    cases cs <;> try contradiction
    cases proof
    simp [Compile.Sample.decision,eq]

def ask (arg : String) := "ti.result_type_of(" ++ arg ++ ")"
def invalid (arg : String) (cmd := "build") :=
  badAt "" ("x:" ++ ask arg) (ask arg) "call-query" cmd
def valid (arg : String) (cmd := "run") :=
  succeeds slow ("x:" ++ ask arg ++ "=42;if x!=42{spin()}") cmd

-- Only the outer application belongs to the intrinsic. Grouping is
-- transparent, but markers, labels and expansion are not grouping.
#guard valid "((plus(x=bottom())))"
#guard invalid "call=plus(1)"
#guard invalid "foo=plus(1)"
#guard invalid "..plus(1)"
#guard invalid "..(plus(1))"
#guard invalid "plus(1),plus(1)"
#guard invalid ""
#guard invalid "plus"
#guard invalid "int(1)"
#guard invalid "ti.result_type_of(plus(1))"
#guard invalid "spin()"
#guard invalid "(#runtime plus(1))"
#guard invalid "(#run plus(1))"
#guard badAt "" "x:ti.result_type_of(plus(x=false))" "false"
#guard invalid "int(true)"
#guard badAt "" "x:ti.result_type_of(int(1.5))" "1.5"
#guard openCase "" "x:ti.result_type_of(plus(unresolved()))"
#guard openCase "" "x:ti.result_type_of(missing(42))"
#guard openCase "" "x:not_the_intrinsic.result_type_of(plus(1))"
#guard succeeds "" "when false {x:ti.result_type_of(..plus(1))}"
#guard succeeds "" "R::ti.result_type_of(plus(1)) when true else ti.result_type_of(..plus(1));x:R=3"

-- Inside the checked call a variadic spread is ordinary placement.
def inner := "xs:=[1,2];x:ti.result_type_of(digits(1,..xs[:]))=42;if x!=42{spin()}"
#guard succeeds RestCases.decimal inner "build"
#guard succeeds RestCases.decimal inner "run"
#guard succeeds RestCases.decimal inner "vet"
#guard badAt RestCases.decimal ("x:" ++ ask "..digits(1,2)") (ask "..digits(1,2)") "call-query"
#guard succeeds (slow ++ "q::ti.result_type_of\nR::q(plus(bottom()))") "x:R=1" "vet"
#guard badAt "q::ti.result_type_of" "x:q(..plus(1))" "q(..plus(1))" "call-query"
#guard succeeds "" "q::plus;x:=q(1);if x!=2{spin()}"
#guard succeeds "" "result_type_of::plus;x:=result_type_of(1);if x!=2{spin()}"
#guard valid "plus(#run bottom())" "build"
#guard valid "plus(#run bottom())" "vet"
#guard valid "plus(#run bottom())" "run"
#guard invalid "..plus(1)" "vet"
#guard invalid "..plus(1)" "run"
#guard badAt "" "x:ti.result_type_of(plus(false))" "false" "program-odin" "run"
#guard badAt "" "x:ti.result_type_of(plus(false))" "false" "program-odin" "vet"
#guard badAt "" "x:ti.result_type_of(plus(false))" "false" "program-odin" "build"

-- The same formation decision is used for a direct call, a type-only
-- request and the argument slot of an omitted dependent type.
open DependentCases (invoke)
def incompatibleDefault := invoke.replace "of(f(x))" "of(f(false))"
def two := ProbeCases.pair ++ invoke ++ "Other::struct{flag:bool,n:int}\n"
#guard succeeds invoke "v:=apply(1,plus);if v!=2{spin()}"
#guard succeeds invoke "v:=apply(R=int,f=plus,x=1);if v!=2{spin()}" "run"
#guard succeeds invoke "v:=apply(1,plus,int)" "vet"
#guard succeeds (invoke.replace "of(f(x))" "of(((f)(x)))") "v:=apply(1,plus)"
#guard succeeds (invoke.replace "ti.result_type_of(f(x))" "(ti.result_type_of(f(x)))") "v:=apply(1,plus)"
#guard badAt incompatibleDefault "v:=apply(1,plus)" "false"
#guard succeeds incompatibleDefault "v:=apply(1,plus,R=int);if v!=2{spin()}"
#guard badAt incompatibleDefault "v:=apply(1,plus,R=bool)" "bool" "call-type"
#guard badAt invoke "v:=apply(1,spin)" "ti.result_type_of(f(x))" "call-query"
#guard badAt invoke "v:=apply(1,plus,bool)" "bool" "call-type"
#guard badAt invoke "v:=apply(R=bool,f=plus,x=1)" "bool" "call-type"
#guard badAt invoke "v:=apply(1,plus,R=bool)" "bool" "call-type" "build"
#guard badAt invoke "v:=apply(1,plus,R=bool)" "bool" "call-type" "vet"
#guard badAt invoke "v:=apply(1,plus,R=bool)" "bool" "call-type" "run"
#guard badAt invoke "v:=apply(1,plus,R=nil)" "nil" "call-type"
#guard badAt invoke "v:=apply(1,plus,R=true)" "true" "call-type"
#guard badAt invoke "v:ti.result_type_of(apply(1,plus,R=bool))" "bool" "call-type"
#guard badAt two "v:=apply(1,pair,R=Other)" "Other" "call-type"
#guard badAt two "v:=apply(1,pair,R=int)" "int" "call-type"
#guard openCase invoke "v:=apply(1,plus,R=missing)"
#guard openCase (invoke.replace "of(f(x))" "of(f(missing))") "v:=apply(1,plus)"

-- The declaration still has a grammar and a scope before the first
-- instance. No concrete callback, result type or host job is supplied.
def usedLater := invoke.replace "of(f(x))" "of(later(x))"
def late := usedLater.replace "later(x))" "later(x)),later:$G"
def wrongShape := invoke.replace "of(f(x))" "of(..f(x))"
def typedHeader := invoke.replace "x:$T,f:$F" "x:int,f:proc(n:int)->int"
#guard succeeds invoke ""
#guard succeeds typedHeader "" "vet"
#guard succeeds incompatibleDefault "" "run"
#guard succeeds ("q::ti.result_type_of\n" ++ invoke.replace "ti.result_type_of" "q") ""
#guard openCase (invoke.replace "ti.result_type_of" "unknown") ""
#guard openCase (invoke.replace "of(f(x))" "of(f(unknown))") ""
#guard openCase (invoke.replace "of(f(x))" "of(f(R{}))") ""
def notCallable := (invoke.replace "f:$F" "f:int").replace "return f(x)" "return x"
#guard badAt notCallable "" "f" "call-type"
#guard badAt notCallable "v:=apply(1,2,R=int)" "f" "call-type"
#guard succeeds ("when false {\n" ++ notCallable ++ "}\n") ""
#guard badAt wrongShape "" "ti.result_type_of(..f(x))" "call-query"
#guard badAt wrongShape "v:=apply(1,plus,R=int)" "ti.result_type_of(..f(x))" "call-query"
#guard badAt usedLater "" "later" "call-type"
#guard badAt usedLater "v:=apply(1,plus,R=int)" "later" "call-type"
#guard badAt (invoke.replace "ti.result_type_of(f(x))" "T") "" "T" "call-type"
#guard badAt (invoke.replace "ti.result_type_of(f(x))" "int") "" "int" "call-type"
#guard (Jobs.error (input late "")).map (·.rule) == some "call-type"
def scalarUse := invoke.replace "return f(x)" "return x"
#guard badAt scalarUse "v:=apply(1,2,R=int)" "f" "call-type"
#guard badAt scalarUse "v:=apply(1,2)" "f" "call-type"
#guard badAt (invoke.replace "ti.result_type_of" "plus") "v:=apply(1,spin,R=int)" "plus" "call-type"
#guard badAt (invoke.replace "ti.result_type_of" "plus") "" "plus" "call-type"
#guard openCase invoke "v:=apply(1,unknown,R=int)"
#guard succeeds ("when false {\n" ++ wrongShape ++ "}\n") "" "run"

-- The next omission must observe the actual choice of this one.
-- The callback types and arities stay identical as the field names change.
def linked := "other::struct{renamed:int,b:bool}\n" ++ ProbeCases.pair ++
  "app::proc(x:$T,f:$F,g:$G,$A:typeid=ti.result_type_of(f(x))," ++
  "$R:typeid=ti.result_type_of(g(A{}.total)))->R{return g(x)}\n"
def changed := linked.replace "A{}.total" "A{}.renamed"
def originalCall := "v:=app(1,pair,plus);if v!=2{spin()}"
def renamedCall := "v:=app(1,pair,plus,A=other);if v!=2{spin()}"
#guard succeeds linked originalCall "build"
#guard succeeds linked originalCall "run"
#guard succeeds linked originalCall "vet"
#guard succeeds changed renamedCall "build"
#guard succeeds changed renamedCall "run"
#guard succeeds changed renamedCall "vet"
#guard badAt changed originalCall "renamed" "program-odin" "run"
#guard badAt linked renamedCall "total" "program-odin" "build"
#guard badAt linked renamedCall "total" "program-odin" "vet"
#guard succeeds linked "v:=app(1,pair,plus,A=other,R=int);if v!=2{spin()}"
#guard openCase linked "v:=app(1,pair,plus,A=missing)"
#guard openCase "" "v:ti.result_type_of(plus(unknown.field))"
#guard badAt "Info::struct{n:int}" "v:ti.result_type_of(plus(Info{}.missing))" "missing"
#guard succeeds "Info::struct{n:int}\nOuter::struct{using info:Info}" "v:ti.result_type_of(plus(Outer{}.n))"

end Production.Standard.General.Source.Raw.Tests.QueryDecisionCases

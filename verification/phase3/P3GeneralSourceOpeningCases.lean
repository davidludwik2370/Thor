import P3GeneralSourceProbeRunCases
import P3GeneralSourceMemberCases

namespace Production.Standard.General.Source.Raw.Tests.OpeningCases
open PartC Request RequestTests MemberCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

def lib := "package calc\nplus::proc(x:int)->int{return x+1}\nForty::40\n" ++
  "R::struct{x:int}\n@private hidden::1\n"

def sample (body : String) (provider := lib) (action := "run") : Input :=
  let src := "import c \"calc\"\nspin::proc(){spin()}\nmain::proc(){" ++ body ++ "}"
  ⟨"/p",[action],[],[],ProbeRunCases.disk src provider ProbeCases.stub⟩

def success (body : String) (provider := lib) (action := "run") :=
  Jobs.out (sample body provider action) == Jobs.expected []

def invalid (body : String) :=
  (Jobs.error (sample body)).any (·.rule == "program-odin")

-- The module is resolved at the statement, including shadowing.
-- Exported names keep their declaration sites for type and value use.
def exercise := "using c;using p:=R{x=Forty};if plus(x)+1!=42{spin()}"
#guard success exercise
#guard success exercise lib "build"
#guard success exercise lib "vet"
#guard success "using (c);if plus(41)!=42{spin()}"
#guard success "using c;using c;if plus(41)!=42{spin()}"
#guard success "using c,c;if Forty+2!=42{spin()}"
#guard success "p:=c.R{41};using c,p;if plus(x)!=42{spin()}"
#guard success "c:=c.R{42};using c;if x!=42{spin()}"
#guard success "using c;{Forty:=2;if Forty!=2{spin()}};if Forty!=40{spin()}"
#guard success "using c;hidden:=2;if Forty+hidden!=42{spin()}"
#guard success "when false {using c};Forty:=42;if Forty!=42{spin()}"
#guard success "using c;later:=2;if Forty+later!=42{spin()}" (lib ++ "when false {later::3}\n")
#guard invalid "plus:=42;using c"
#guard invalid "using c;Forty:=2"
#guard invalid "using c.plus"
#guard invalid "using c.R"
#guard (Jobs.sample (sample "using c;_=hidden")).isNone
#guard (Jobs.sample (sample "{using c};_=plus(41)")).isNone
#guard (Jobs.sample (sample "_=plus(1);using c")).isNone
#guard (Jobs.sample (sample "c:=c.R{};using c;_=Forty")).isNone
#guard MemberCases.rejected "p:=P{};using p,q"
#guard MemberCases.rejected "p:=P{};using p,p"
#guard MemberCases.rejected "using P"
#guard MemberCases.rejected "using spin"
#guard MemberCases.rejected "using 1"
#guard MemberCases.rejected "using _"
#guard MemberCases.rejected "k::42;using k"
#guard MemberCases.rejected "using P{}"
#guard works "p:=P{x=41};using (p);if x+1!=42{spin()}"

end Production.Standard.General.Source.Raw.Tests.OpeningCases

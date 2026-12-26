import P3GeneralSourceContractCases
import P3GeneralSourceFormatCases
import P3GeneralSourceOpeningCases

namespace Production.Standard.General.Source.Raw.Tests.ContractRuns
open PartC Process Request ContractCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

def run (decl body : String) (cmd := "build") :=
  files ("import \"core:fmt\"\n" ++ decl ++ "\nmain::proc(){" ++ body ++ "}") cmd

def demo := "values ~:= make([]int, 3)
values[2] = 42
last :> suffix(values)
fmt.println(last[0])"

def output (decl body : String) (cmd := "build") :=
  (FormatCases.execute (run decl body cmd)) == (FormatCases.expected ["42\n"])
def rejected (decl body : String) (cmd := "build") :=
  (Jobs.error (run decl body cmd)).map (fun c => (c.rule,c.location.2,c.related.map Prod.snd))

def proofBody := "xs := make([]int,2);xs[1]=42;ys:=tail(xs);fmt.println(ys[0]);delete(xs)"


#guard output suffix demo
#guard output suffix demo "run"
#guard output suffix demo "vet"
#guard output borrow proofBody
#guard output poly (caller ++ "fmt.println(size(xs)+39);delete(xs)")
#guard output (write.replace "xs[0]=1" "xs[0]=42") (caller ++ "put(xs);fmt.println(xs[0]);delete(xs)")
#guard rejected (write.replace ".write" ".read") "" == some ("contract-read", (43, 52), [(75, 82)])
#guard rejected consume (caller ++ "drop(xs);delete(xs)") == some ("contract-check", (131, 141), [(122, 130)])
#guard rejected consume (caller ++ "drop(xs[:])") == some ("contract-check", (122, 133), [])
#guard rejected (choose.replace "if ok" "if !ok") "" == some ("contract-guard", (33, 63), [])
#guard rejected (consume.replace "delete(xs)" "") "" == some ("contract-consume", (43, 55), [(69, 71)])
#guard rejected borrow (caller ++ "ys:=tail(xs);delete(xs);a:=ys[0]") == some ("contract-check", (173, 175), [(159, 169)])
#guard rejected alloc "xs:=build(2)" == some ("contract-return-owned", (124, 132), [])
#guard output pass (caller ++ "xs[0]=42;ys:=move(xs);fmt.println(ys[0]);delete(ys)")
#guard output consume (caller ++ "drop(xs);fmt.println(42)")
#guard output choose (caller ++ "ok:=maybe(xs,true);if !ok{delete(xs)};fmt.println(42)")
#guard rejected consume (caller ++ "drop(xs);delete(xs)") "run" == some ("contract-check", (131, 141), [(122, 130)])
#guard rejected consume (caller ++ "drop(xs);delete(xs)") "vet" == some ("contract-check", (131, 141), [(122, 130)])

#guard output ContractCases.loop "xs~:=make([]int,1);xs[0]=41;increment(xs);fmt.println(xs[0])"
#guard output copyBoth "xs~:=make([]int,1);ys~:=make([]int,1);xs[0]=42;copyBoth(xs,ys);fmt.println(ys[0])"
def provider := "package calc\n" ++ consume
#guard OpeningCases.success (caller ++ "c.drop(xs)") provider
#guard (Jobs.error (OpeningCases.sample (caller ++ "c.drop(xs);delete(xs)") provider)).any
  (·.rule == "contract-check")

end Production.Standard.General.Source.Raw.Tests.ContractRuns

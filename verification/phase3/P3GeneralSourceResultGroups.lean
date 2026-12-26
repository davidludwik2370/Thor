import P3GeneralSourceStartupCases

namespace Production.Standard.General.Source.Raw.Tests.ResultGroups
open PartC Startup RequestTests Request InitialData StartupCases
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def marks := "trace:int
mark::proc \"contextless\"(n:int)->int{trace=trace*10+n;return n}
"
def selection := "switch{case true:mark(1),mark(2);case:mark(3),mark(4)}"
def runtime := "x,y:=" ++ selection
def staticGroup := "x,y:=#" ++ selection

#guard full (marks ++ runtime) "trace!=12||x!=1||y!=2" == Jobs.expected []
#guard full (marks ++ runtime) "trace!=12||y!=2" "build" == Jobs.expected []
#guard full (marks ++ runtime) "trace!=12||x!=1" "vet" == Jobs.expected []
#guard full (marks ++ runtime) "trace!=0" == Jobs.expected []
#guard full (marks ++ "_,y:=" ++ selection) "trace!=12||y!=2" == Jobs.expected []
#guard full (marks ++ "x,_:=" ++ selection) "trace!=12||x!=1" == Jobs.expected []
#guard full (marks ++ "x,y:=(" ++ selection ++ ")") "trace!=12||y!=2" == Jobs.expected []
#guard full (marks ++ "x,y:int=" ++ selection) "trace!=12||y!=2" == Jobs.expected []
#guard full (marks ++ staticGroup) "trace!=2||y!=2" == Jobs.expected []
#guard full (marks ++ staticGroup) "trace!=1||x!=1" == Jobs.expected []
#guard full (marks ++ staticGroup) "trace!=12||x!=1||y!=2" == Jobs.expected []
#guard full (marks ++ "_,y:=#" ++ selection) "trace!=2||y!=2" == Jobs.expected []
#guard full (marks ++ "x,y:=#switch{case true:1,mark(x);case:0,0}") "x!=1||y!=1||trace!=1" ==
  Jobs.expected []
#guard full (marks ++ runtime ++ "\nz:=mark(3)") "trace!=312||x!=1||y!=2||z!=3" == Jobs.expected []
#guard full (marks ++ runtime ++ "\nz:=mark(x+2)") "trace!=123||z!=3" == Jobs.expected []
#guard full (marks ++ "z:=mark(3)\n" ++ runtime) "trace!=312||z!=3||y!=2" == Jobs.expected []
#guard full (marks ++ "x,y:=switch{case true:pair();case:0,0}
pair::proc \"contextless\"()->(int,int){return mark(1),mark(2)}") "trace!=12||y!=2" == Jobs.expected []
#guard full (marks ++ "x,text:=switch{case true:mark(1),\"ok\";case:0,\"bad\"}
later:=x+1") "trace!=1||later!=2||text!=\"ok\"" == Jobs.expected []
#guard full "a,b:>switch{case true:[1,2],3;case:[4,5],6}" "a[-1]!=2||b!=3" == Jobs.expected []
#guard full "k,v:=switch{case true:(switch{case true:9;case:0}),\"nested\";case:0,\"other\"}"
  "k!=9||v!=\"nested\"" == Jobs.expected []

-- Capture an effectful selector once. Different live consumers can
-- require the same producer, and an arm can itself return a group.
def withSubject := "x,y:=switch mark(1){case 1:mark(2),mark(3);case:mark(4),mark(5)}
p:=x+y
q:=x*y"
#guard full (marks ++ withSubject) "trace!=123||p!=5||q!=6" == Jobs.expected []
#guard full (marks ++ withSubject) "trace!=123||q!=6" "vet" == Jobs.expected []
#guard full (marks ++ "x,y:=switch{case false:mark(1),mark(2);case:mark(3),mark(4)}")
  "trace!=34||x!=3||y!=4" == Jobs.expected []
#guard full (marks ++ "x,y:=switch{case ok:mark(1),mark(2);case:mark(3),mark(4)}
ok:=mark(5)>0") "trace!=512||x!=1" == Jobs.expected []
#guard full (marks ++ "x,y:=switch{case true:mark(1),mark(2);case:0,0}
z,w:=switch{case true:mark(x+2),mark(y+2);case:0,0}") "trace!=1234||w!=4" ==
  Jobs.expected []
#guard full (marks ++ "x,y:=#switch{case false:bad(),unknown;case:mark(1),mark(2)}")
  "trace!=2||y!=2" == Jobs.expected []
#guard full "x,y:=switch{case true:1,#run twice(21);case:0,0}" "x!=1||y!=42" ==
  Jobs.expected [42]
#guard full "x,y:=#switch{case true:1,#run twice(21);case:0,0}" "x!=1||y!=42" ==
  Jobs.expected [42]
#guard full "x,y:>(switch{case true:1,2;case:0,0})" "x!=1||y!=2" == Jobs.expected []
#guard full "x,y:=switch{case true:1,2;case:0,0}
@(init) start::proc \"contextless\"(){y+=x}" "y!=3" == Jobs.expected []

-- Check all positions before liveness, including discarded outputs.
def noProgram (src : String) := (full src "false").isNone
#guard noProgram "a,b:int=switch{case true:1,false;case:2,3}"
#guard noProgram "a,_:int=switch{case true:1,false;case:2,3}"
#guard noProgram "a,b:=switch{case true:1,2;case:3}"
#guard noProgram "a,b:=switch{case true:1,2;case:break}"
#guard noProgram "a,b:=switch{case true:1,2}"
#guard noProgram "a,b:=#switch{case true:1;case:3,4}"
#guard noProgram "a,b:=switch{case true:a,2;case:3,4}"
#guard noProgram "a,b:>switch{case true:[1,2],3;case:[4,5],6}
@(init) start::proc \"contextless\"(){a[0]=5}"
#guard noProgram "a,b:=pair()\npair::proc \"contextless\"()->(int,int){return 1,2}"

-- Invalid observable predictions must actually reach the distinguishing
-- branch, rather than relying on an unsupported program yielding none.
def wrong (src cond : String) :=
  let file := Jobs.helpers ++ src ++ "\nmain::proc(){if " ++ cond ++ "{spin()}}"
  (Jobs.sample (files file)).any (fun z => match z.leaf with
    | .executable _ => (Jobs.out (files file)).isNone
    | _ => false)
#guard wrong (marks ++ runtime) "trace!=1||x!=1"
#guard wrong (marks ++ staticGroup) "trace!=12||x!=1"
#guard wrong (marks ++ runtime ++ "\nz:=mark(3)") "trace!=123||y!=2||z!=3"
#guard wrong (marks ++ withSubject) "trace!=123123||p!=5||q!=6"

-- Compare contents of equal-width strings after startup and after
-- mutation. Lexicographic order is on bytes, with the shorter equal
-- prefix first. These same tests apply to locals and constant values.
#guard full "t:=\"ab\"" "t!=\"ab\"||t==\"ac\"||t<\"ab\"||t>\"ab\"" == Jobs.expected []
#guard full "t:=\"ab\"" "t>=\"abc\"||t<=\"a\"||t>=\"ac\"||\"aa\">=t" == Jobs.expected []
#guard full "s:=\"\"\nt:=s" "t!=\"\"||t>=\"a\"||\"a\"<=t" == Jobs.expected []
#guard full "s:=\"first\"\nt:=s\n@(init) start::proc \"contextless\"(){s=\"later\"}"
  "t!=\"first\"||s!=\"later\"||s==t" == Jobs.expected []
#guard full "α:=\"é\"" "α!=\"é\"||α<=\"z\"" == Jobs.expected []
#guard wrong "s:=\"ab\"" "s!=\"ac\""
#guard noProgram "s:=\"ab\"\nt:=s+\"cd\""
#guard noProgram "s:=\"ab\"\nt:=s==0"


-- A later read through a copied header needs the original bytes even
-- after the first slot has been replaced. Read both during finalization.
def images := "a:=\"alpha\"\nb:=\"bravo\"\ncopy:=a
@(init) begin::proc \"contextless\"(){a=b}
@(fini) finish::proc \"contextless\"(){if copy!=\"alpha\"||b!=\"bravo\"{loop()}}
loop::proc \"contextless\"(){loop()}"
#guard full images "a!=b||a==copy" == Jobs.expected []
#guard full images "a!=\"bravo\"" "build" == Jobs.expected []
#guard full images "copy!=\"alpha\"" "vet" == Jobs.expected []
#guard full "s:=\"ab\"\nt:=\"ab\"" "s!=t||t<s||t>s" == Jobs.expected []
#guard full "s:=\"long\"\nt:=s" "t<\"long\"||t>\"long\"" == Jobs.expected []
#guard Jobs.out (files "main::proc(){a:=\"hi\";b:=\"ha\";if a==b||a<b{spin()}}
spin::proc(){spin()}") == Jobs.expected []


end Production.Standard.General.Source.Raw.Tests.ResultGroups

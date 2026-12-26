import P3GeneralSourceJobCases
import P3GeneralSourceInputCases
import P3GeneralSourceOpenings
namespace Production.Standard.General.Source.Raw.Tests.ImportCases
open PartC Sequence.Fold Packages.Tests RequestTests Request
open ThorFrontResolve (spelling)
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 15000000

def providerText := "package numbers\nplus::proc(x:int)->int{return x+1}\n" ++
  "Forty::40\n@private hidden::1\n"
def source (uses body : String) :=
  "package main\n" ++ uses ++ "\nspin::proc(){spin()}\nmain::proc(){" ++ body ++ "}\n"
def inputAt (uses body : String) (cmd := "run") (lib := providerText)
    (other := "package other\nForty::42\n") : Input :=
  ⟨"/p",[cmd],[],[],Packages.Tests.disk (source uses body) lib other⟩

def good (uses body : String) (cmd := "run") (lib := providerText) :=
  Jobs.out (inputAt uses body cmd lib) == Jobs.expected []
def issue (uses : String) (cmd := "run") (lib := providerText) :=
  (Jobs.error (inputAt uses "" cmd lib)).map fun c => (c.phase,c.rule,c.location)
def explained (uses : String) (cmd := "run") (lib := providerText) :=
  (issue uses cmd lib).any fun (phase,rule,_) => phase == "check" && rule == "names-import"
def openCase (uses : String) (lib := providerText) :=
  (Jobs.sample (inputAt uses "" "run" lib)).isNone
def call := "if calc.plus(calc.Forty)!=41{spin()}"
def direct := "if plus(Forty)!=41 || calc.plus(Forty)!=41{spin()}"
def selectBoth := "import \"calc\" / Forty, plus"
def wildcard := "import * \"calc\""
def missing := "import _ \"calc\" / Forty, missing"
def twice := "import _ \"calc\" / Forty, Forty"
def unknownAPI := "import _ \"core:math\" / notKnown"
def inactiveLib := "package numbers\nwhen false { Forty::40 }\nplus::proc(x:int)->int{return x+1}\n"

-- Package declaration, directory and alias all differ. Qualified and
-- unqualified calls must enter the same original procedure.
#guard good "import \"calc\"" call
#guard good "import a \"calc\"\nimport b \"calc\"" "if a.plus(b.Forty)!=41{spin()}"
#guard good "import c \"calc\" / plus" "if plus(c.Forty)!=41{spin()}"
#guard good "import _ \"calc\" / plus\nimport _ \"calc\" / Forty" "if plus(Forty)!=41{spin()}"
#guard good selectBoth direct
#guard good selectBoth direct "build"
#guard good selectBoth direct "vet"
#guard good wildcard direct
#guard good wildcard "Forty:=1;if plus(Forty)!=2 || calc.Forty!=40{spin()}"
#guard good wildcard "if plus(1)!=2{spin()}" "run" inactiveLib
#guard good wildcard "if plus(41)!=42{spin()}" "run"
  "package numbers\nwhen true { plus::proc(x:int)->int{return x+1} }\n"
#guard good "import _ \"calc\" / plus" "if plus(3)!=4{spin()}" "build"
  "package numbers\nimport _ \"../leaf\" / Forty\nplus::proc(x:int)->int{return x+1}\n"

-- Check the real file scope even for a name which is never called.
def table (uses : String) :=
  Tests.indexOf [⟨"/p","main.thor",ThorFrontResolve.spelling (source uses "")⟩,
    ⟨"/p/calc","math.thor",ThorFrontResolve.spelling providerText⟩]
def target (uses n : String) (member : Option String := none) :=
  Tests.lookup (table uses) "/p/main.thor" n member
#guard target selectBoth "plus" == some ("/p/calc/math.thor",16,20)
#guard target selectBoth "calc" (some "plus") == target wildcard "plus"
#guard target "import _ \"calc\" / plus" "calc" == none
#guard target "import \"calc\"" "plus" == none
#guard target "import \"calc\" / plus" "Forty" == none
#guard target wildcard "numbers" == none
#guard target wildcard "hidden" == none
#guard target wildcard "calc" (some "hidden") == none

-- Exact byte offsets include comments and non-ASCII text. These names
-- are checked even if the program never reads them.
def failure (lo hi : Nat) := some ("check","names-import","/p/main.thor",lo,hi)
#guard issue missing == failure 38 45
#guard issue missing "build" == failure 38 45
#guard issue missing "vet" == failure 38 45
#guard issue "import _ \"calc\" / Forty, /* é */ missing" == failure 47 54
#guard issue "import _ \"calc\" / hidden" == failure 31 37
#guard issue "import _ \"calc\" / Forty" "run" inactiveLib == failure 31 36
#guard issue "import _ \"calc\" / Forty" "run"
  "package numbers\nimport _ \"../leaf\" / Forty\nb::2\n" == failure 31 36
#guard issue "import _ \"calc\" / missing\nK::#run foo()\nfoo::proc()->int{return 2}" == failure 31 38
#guard issue twice == failure 38 43
#guard issue "import _ \"calc\" / Forty\nimport _ \"leaf\" / Forty" == failure 55 60
#guard issue "import _ \"calc\" / Forty\nimport * \"leaf\"" == failure 44 45
#guard issue (wildcard ++ "\nimport * \"leaf\"") == failure 36 37
#guard issue (wildcard ++ "\nForty::1") == failure 29 34
#guard issue (wildcard ++ "\nForty::1") "build" inactiveLib == failure 29 34
#guard issue "import a \"calc\"\nimport a \"leaf\"" == failure 36 37
#guard issue "import \"calc\"\nimport \"calc\"" == failure 34 40
#guard explained "import _ \"calc\" / Forty\nForty::1"
#guard explained "import _ \"calc\" / Forty\nimport _ \"calc\" / Forty"
#guard explained "import _ \"calc\" / hidden" "vet" "package calc\n@(private=\"file\") hidden::1\n"

-- Incomplete export information or a missing static answer cannot be
-- promoted to a name error. Mixed qualifier/member conflicts stay open.
#guard openCase unknownAPI
#guard openCase "import * \"core:math\""
#guard openCase "import _ \"calc\" / Forty" "package numbers\nwhen unknown { Forty::40 }\n"
#guard openCase "import Forty \"calc\" / Forty"
#guard openCase "import Forty \"calc\"\nimport _ \"calc\" / Forty"

-- Static selection asks about one spelling. A settled guard can explain
-- a bad opening, but never grants a final scope to a conflicting file.
def selection (uses : String) (lib := providerText) := do
  let s ← Tests.indexOf [⟨"/p","main.thor",ThorFrontResolve.spelling (source uses "")⟩,
    ⟨"/p/calc","math.thor",ThorFrontResolve.spelling lib⟩]
  return ((Question.decisions s).map (List.map Prod.snd), (Question.solve s).isSome)

def guarded := wildcard ++ "\nwhen true { Forty::1 }"
def dependent := "import _ \"calc\" / flag, missing\nwhen flag { chosen::1 }"
def qualified := "import c \"calc\" / missing\nwhen c.flag { chosen::1 }"
def forward := "import _ \"calc\" / flag\nwhen flag { chosen::1 }"
def later := "import _ \"calc\" / missing\nwhen gate { answer::1 }\nwhen true { gate::true }"
def yes := "package numbers\nflag::true\n"
def clash := "package numbers\nflag::true\nflag::false\n"
def delayedFlag := "package numbers\nwhen true { flag::true }"

#guard selection guarded == some (some [true],false)
#guard issue guarded == failure 41 46
#guard issue guarded "build" == failure 41 46
#guard issue guarded "vet" == failure 41 46
#guard issue "import _ \"calc\" / Forty, plus\nok::true\nwhen ok { plus::1 }" == failure 62 66
#guard issue (missing ++ "\nwhen true {unused::1}") == failure 38 45
#guard issue (twice ++ "\nwhen true {x::1}") == failure 38 43
#guard issue "import _ \"calc\" / hidden\nwhen true { y::2 }" == failure 31 37
#guard selection later == some (some [true,true],false)
#guard issue later == failure 31 38
#guard selection forward delayedFlag == some (some [true,true],true)
#guard good forward "if chosen!=1{spin()}" "run" delayedFlag
#guard issue dependent "run" yes == failure 37 44
#guard issue qualified "run" yes == failure 31 38
#guard selection qualified delayedFlag == some (some [true,true],false)
#guard selection dependent "package numbers\nflag::false\n" == some (some [false],false)
#guard selection dependent (yes ++ "other::false\nother::true\n") == some (some [true],false)

-- Preserve shadowing. Do not recover a guard by selecting the first
-- duplicate, ignoring a missing requested name or assuming a wildcard.
def unavailable := some ((none : Option (List Bool)),false)
#guard selection "import _ \"calc\" / true, missing\nwhen true {}" == unavailable
#guard selection "import _ \"calc\" / true, missing\nwhen true {}"
  "package numbers\ntrue::false\n" == some (some [false],false)
#guard selection "import _ \"calc\" / missing\nwhen true { true::false }" == unavailable
#guard selection dependent clash == unavailable
#guard selection qualified clash == unavailable
#guard selection qualified "package numbers\nflag::false\nflag::true\n" == unavailable
#guard selection qualified (yes ++ "when true { flag::false }") == unavailable
#guard selection "import _ \"calc\" / flag, missing, flag\nwhen flag {}" yes == unavailable
#guard selection "import * \"calc\"\nwhen flag { flag::true }" yes == unavailable
#guard selection "import * \"core:math\"\nwhen true {}" == unavailable
#guard selection (unknownAPI ++ "\nwhen true {}") == some (some [true],false)
#guard openCase (unknownAPI ++ "\nwhen true {}")

-- Live global bindings designate the original slot in both forms.
-- A declaration in a sibling file keeps its own independent spelling.
def live := "package numbers\ncounter:int=1\ninc::proc(){counter+=1}\n"
def across := Tests.indexOf [
  ⟨"/p","main.thor",ThorFrontResolve.spelling (source "import \"calc\" / counter" "")⟩,
  ⟨"/p","next.thor",ThorFrontResolve.spelling "package main\ncounter::10\n"⟩,
  ⟨"/p/calc","math.thor",ThorFrontResolve.spelling live⟩]
#guard Tests.lookup across "/p/main.thor" "counter" == some ("/p/calc/math.thor",16,23)
#guard Tests.lookup across "/p/main.thor" "calc" (some "counter") == some ("/p/calc/math.thor",16,23)
#guard Tests.lookup across "/p/next.thor" "counter" == some ("/p/next.thor",13,20)
#guard Tests.lookup across "/p/next.thor" "calc" == none
#guard good "import _ \"calc\"" ""
#guard good (wildcard ++ "\nwhen false {Forty::2}") direct
#guard issue (wildcard ++ "\nwhen 1==1 { Forty::1 }") == failure 41 46

def runtime (src lib root : String) : ThorShipReads.World
  | .binding dir => if dir == root ++ "/basic" then some (.resolved dir)
                    else Packages.Tests.disk src "" "" (.binding dir)
  | .listing dir => if dir == root ++ "/basic" then some (.members ["basic.thor"])
                    else Packages.Tests.disk src "" "" (.listing dir)
  | .file dir f => if dir == root ++ "/basic" && f == "basic.thor" then
      some (.data (ThorFrontResolve.spelling ("package basic\n" ++ lib ++ "\n")))
    else Packages.Tests.disk src "" "" (.file dir f)
  | q => Packages.Tests.disk src "" "" q

def installedWith (lib uses body cmd : String) (custom : Bool) :=
  let opts := if custom then ["-collection:thor=/lib"] else []
  let disk := runtime (source uses body) lib (if custom then "/lib" else "/src/runtime")
  Jobs.out ⟨"/p",cmd::opts,[],[],disk⟩ == Jobs.expected []
def installed (uses body : String) (cmd := "run") (custom := false) :=
  let lib := "increment::proc(x:int)->int{return x+" ++ (if custom then "2" else "1") ++ "}"
  installedWith lib uses body cmd custom
def basic := "import * \"thor:basic\""
def basicBody := "if increment(40)!=41 || basic.increment(41)!=42{spin()}"

-- Same physical-file rules for installed and rebound collections. No
-- summary may override an available procedure body.
#guard installed basic basicBody
#guard installed basic basicBody "build"
#guard installed basic basicBody "vet"
#guard installed "import b \"thor:basic\" / increment" "if b.increment(1)!=2{spin()}"
#guard installed "import _ \"thor:basic\" / increment" "if increment(1)!=2{spin()}"
#guard installed basic "if increment(40)!=42{spin()}" "run" true
#guard installed basic "increment:=7;if increment!=7 || basic.increment(41)!=42{spin()}"

end Production.Standard.General.Source.Raw.Tests.ImportCases

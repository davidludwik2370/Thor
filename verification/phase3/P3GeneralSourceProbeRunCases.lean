import P3GeneralSourceJobCases
import P3GeneralSourceProbeCases

namespace Production.Standard.General.Source.Raw.Tests.ProbeRunCases
open PartC RequestTests Process Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

open ProbeCases (ti pair)

def disk (src lib support : String) : ThorShipReads.World
  | .binding "/src/runtime/intrinsics" => some (.resolved ProbeCases.root)
  | .listing "/src/runtime/intrinsics" => some (.members ["intrinsics.thor"])
  | .file "/src/runtime/intrinsics" "intrinsics.thor" => some (.data (ThorFrontResolve.spelling support))
  | q => Packages.Tests.disk ("package main\n" ++ src ++ "\n") lib "" q

def input (decls block : String) (command := "build") (flags : List String := [])
    (support := ProbeCases.stub) : Input :=
  ⟨"/p",command :: flags,[],[],disk (ti ++ Jobs.helpers ++ decls ++
    "\nmain :: proc() {" ++ block ++ "}") "" support⟩

def succeeds (decls block : String) (cmd := "build") :=
  Jobs.out (input decls block cmd) == Jobs.expected []

def openCase (decls block : String) := (Jobs.sample (input decls block)).isNone

-- Locate the last written occurrence to distinguish a use from the
-- same token in a helper or a shadowed declaration. Sites count bytes.
def atLocation (request : Input) (source text rule file : String) : Bool := Id.run do
  let some e := Jobs.error request | return false
  let suffix :: _ :: _ := (source.splitOn text).reverse | return false
  let stop := source.utf8ByteSize - suffix.utf8ByteSize
  return e == ⟨"check",rule,(file,stop - text.utf8ByteSize,stop),[]⟩

def badAt (decls block text : String) (rule := "program-odin") (cmd := "build") :=
  atLocation (input decls block cmd)
    ("package main\n" ++ ti ++ Jobs.helpers ++ decls ++ "\nmain :: proc() {" ++ block ++ "}\n")
    text rule "/p/main.thor"

def slow := "bottom :: proc() -> int {spin();return 3}\n"
def aliasR := slow ++ "R :: ti.result_type_of(plus(bottom()))\n"
def bodyR := "x:R=3;if x!=3{spin()}"

#guard succeeds "" ""
#guard succeeds aliasR bodyR
#guard succeeds aliasR bodyR "run"
#guard succeeds aliasR bodyR "vet"
#guard succeeds slow "x:ti.result_type_of(plus(bottom()))=4;if x!=4{spin()}"
#guard succeeds slow "R::ti.result_type_of(plus(bottom())); x:R; if x!=0{spin()}"
#guard succeeds slow "x:R=1;R::ti.result_type_of(bottom());if x!=1{spin()}"
#guard badAt slow "x:ti.result_type_of(plus(true))=4" "true"
#guard openCase slow "x:ti.result_type_of(plus(bottom()))=false"
#guard badAt slow "x:ti.result_type_of(spin())" "ti.result_type_of(spin())" "call-query"
#guard badAt slow "R::ti.result_type_of(plus(true))" "true"
#guard badAt slow "ti:=2; x:ti.result_type_of(plus(3))" "ti.result_type_of"
#guard badAt slow "plus:=2; x:ti.result_type_of(plus(3))" "ti.result_type_of(plus(3))" "call-query"
#guard openCase aliasR "x:R=true"
#guard openCase aliasR "R:=0;x:R=1"
#guard openCase (slow ++ "R::ti.result_type_of(plus(missing()))") ""
#guard badAt (slow ++ "R::ti.result_type_of(plus(false))") "" "false"
#guard openCase (slow ++ "R::ti.result_type_of(bottom())\nA::A") ""
#guard succeeds (slow ++ "query :: ti.result_type_of\nR :: query(plus(bottom()))") bodyR
#guard succeeds slow "q::ti.result_type_of;R::q(plus(bottom()));x:R=2;if x!=2{spin()}"
#guard succeeds (pair ++ "R::ti.result_type_of(pair(1))") ""
#guard (api (input (pair ++ "R::ti.result_type_of(pair(1))") "")).map (·.reflection) ==
  some [("R","struct{total:int,valid:bool}")]
#guard (api (input aliasR bodyR)).map (·.modules) == some ["main"]
#guard (api (input aliasR bodyR)).map (·.reflection) == some [("R","int")]
#guard (Jobs.sample (input aliasR bodyR "run" [] (ProbeCases.stub.replace "false" "true"))).isNone

-- Existing storage, argument conversion and new lexical bindings
-- consume the answer. No call in the type adds an executable edge.
def compute := aliasR ++ "f::proc(x:R)->R{return x+1}\n"
#guard succeeds compute "x:=f(41);if x!=42{spin()}"
#guard openCase compute "x:=f(false)"
#guard succeeds aliasR "rs:[2]R;rs[0]=1;if rs[0]!=1{spin()}"
#guard succeeds slow "R::ti.result_type_of(bottom());rs:=[2]R{1,2};if rs[1]!=2{spin()}"
#guard succeeds slow "R::ti.result_type_of(bottom());rs ~:=make([]R,2);rs[1]=9;if rs[1]!=9{spin()}"
#guard succeeds slow "R::ti.result_type_of(bottom());rs ~:=make([dynamic]R,0);append(&rs,42);if rs[0]!=42{spin()}"
#guard succeeds slow "n:=5;x:ti.result_type_of(plus(n))=1;if x!=1{spin()}"
#guard badAt slow "n:=false;x:ti.result_type_of(plus(n))=1" "n"
#guard openCase slow "n:=5;R::ti.result_type_of(plus(n));x:R=1"
#guard succeeds slow "R::ti.result_type_of(plus(1));{R::bool;b:R=true;if !b{spin()}};x:R=1;if x!=1{spin()}"
#guard succeeds slow "R::ti.result_type_of(plus(1));{plus:=false;x:R=4;if x!=4{spin()}}"
#guard succeeds slow "R::ti.result_type_of(plus(1));plus:=false;x:R=4;if x!=4{spin()}"
#guard openCase slow "x:R=4;plus:=false;R::ti.result_type_of(plus(1))"
#guard openCase slow "R::ti.result_type_of(bottom());x:R=1;R::int"
#guard succeeds slow "when false {R::ti.result_type_of(nope())};x:=1"

def pure := slow ++ "answer::fn(n:int)->int{R::ti.result_type_of(plus(n)); x:R=n; x+1}\n"
#guard succeeds pure "n:=41;x:=answer(n);if x!=42{spin()}" "run"
#guard Jobs.out (input pure "x:=answer(41);if x!=42{spin()}" "run") == Jobs.expected [42]
#guard Jobs.out (input pure "x:=#run answer(41);if x!=42{spin()}") == Jobs.expected [42]
#guard Jobs.out (input aliasR bodyR "build" Jobs.aggressive) == Jobs.expected []
#guard Jobs.out (input aliasR bodyR "vet" Jobs.required) == Jobs.expected []
#guard Jobs.out (input "forever::fn()->int{forever()}\nR::ti.result_type_of(forever())" bodyR "run"
  Jobs.required) == Jobs.expected []
#guard badAt "test::fn(x:int)->int{R::ti.result_type_of(plus(false));x}" "" "false"

-- A renamed project procedure and an SDK query can coexist. Neither
-- the type-only marker nor the direct constant alias can be executed.
#guard succeeds "result_type_of::proc(x:int)->int{return x+1}\nR::ti.result_type_of(plus(1))"
  "x:R=result_type_of(3);if x!=4{spin()}"
#guard openCase "q::ti.result_type_of" "x:=q(plus(1))"
#guard badAt "q::ti.result_type_of" "R::q(plus(false));x:R" "false"
#guard openCase "q::ti.result_type_of" "q:=3;R::q(plus(2));x:R"
#guard openCase "" "R::ti.result_type_of(plus(1));x:=R"
#guard openCase "" "x:=ti.result_type_of(plus(1))"
#guard badAt "f::proc()->int{ return false }\nR::ti.result_type_of(f())" bodyR "false"
#guard succeeds "" "x:ti.result_type_of(plus(1))=4; if x!=4{spin()}"
#guard succeeds "plus_type::ti.result_type_of(plus(1))\nf::proc(n:plus_type)->plus_type{return n}"
  "x:ti.result_type_of(f(1))=4; if x!=4{spin()}" "vet"
#guard badAt "f::proc(n:ti.result_type_of(plus(false)))->int{return 0}" "" "false"
#guard succeeds "f::proc(n:ti.result_type_of(plus(1)))->int{return n}" "if f(5)!=5{spin()}"
#guard succeeds slow "x:ti.result_type_of(plus(1))=3; if x!=3 {spin()}" "build"
#guard badAt slow "x:ti.result_type_of(plus(1)/2)=3" "ti.result_type_of(plus(1)/2)" "call-query"
#guard badAt slow "x:ti.result_type_of(plus(1)+1)=3" "ti.result_type_of(plus(1)+1)" "call-query"
#guard badAt slow "x:ti.result_type_of(plus(1),2)=3" "ti.result_type_of(plus(1),2)" "call-query"
#guard badAt slow "x:ti.result_type_of(plus(1),plus(1))=3" "ti.result_type_of(plus(1),plus(1))" "call-query"
#guard badAt slow "x:ti.result_type_of()=3" "ti.result_type_of()" "call-query"
#guard badAt slow "x:ti.result_type_of(thing=plus(1))=3" "ti.result_type_of(thing=plus(1))" "call-query"

def edges (src : String) (name := "inspect") := do
  let s ← ProbeCases.project (ti ++ src)
  let a := Question.answers (← Question.solve s)
  let k ← resolve s a ⟨("/p/s.thor",0,0),name,none,[]⟩
  let r ← Body.routine s a Packages.Tests.input.command k.site
  return (r.calls.length, r.uses.length)
def via := "inspect::proc(cb:proc(a:int)->int,n:int)->int{R::ti.result_type_of(cb(n));x:R=1;return x}\n"
#guard (edges via).map Prod.fst == some 0
#guard (edges (via.replace "cb(n)" "cb(a=n)")).isSome
#guard (edges (via.replace "cb(n)" "cb(x=n)")).isNone
#guard (edges (via.replace "cb(n)" "cb(true)")).isNone
#guard (edges (via.replace "cb(n)" "cb()")).isNone
#guard (edges (via.replace "cb(n)" "cb(n,n)")).isNone
#guard (edges (via.replace "x:R=1" "x:R=true")).isNone
#guard (edges (via.replace "cb:proc(a:int)->int" "cb:int")).isNone
#guard (edges (via.replace "cb:proc(a:int)->int" "cb:proc(a:int)")).isNone
#guard (edges (slow ++ "inspect::proc()->int{x:ti.result_type_of(bottom());return x}")).map Prod.fst == some 0
#guard (edges (slow ++ "inspect::proc()->int{return bottom()}")).map Prod.fst == some 1

-- Declaration-site import and alias lookup must survive a second file.
def projectInput (lib : String) : Input :=
  ⟨"/p",["run"],[],[],disk "import c \"calc\"\nmain::proc(){x:c.R=7;_ = x}" lib ProbeCases.stub⟩
def provider := "package calc\n" ++ ti ++ slow ++ Jobs.helpers ++ "R::ti.result_type_of(plus(bottom()))\n"
#guard Jobs.out (projectInput provider) == Jobs.expected []
#guard (Jobs.sample (projectInput (provider.replace "ti.result_type_of" "other.result_type_of"))).isNone
#guard (Jobs.sample (projectInput (provider.replace "R::" "@private R::"))).isNone
#guard atLocation (projectInput (provider.replace "plus(bottom())" "plus(true)"))
  ("package calc\n" ++ ti ++ slow ++ Jobs.helpers ++ "R::ti.result_type_of(plus(true))\n")
  "true" "program-odin" "/p/calc/math.thor"
-- Resolving the same spelling to a user package cannot designate a
-- type service. The ordinary call there must stay executable.
def rebound (block : String) : Input :=
  let src := "package main\n" ++ ti ++ Jobs.helpers ++ "main::proc(){" ++ block ++ "}\n"
  let lib := "package calc\nresult_type_of::proc(n:int)->int{return n+4}\n"
  ⟨"/p",["run"],[],[],fun
    | .binding "/src/runtime/intrinsics" => some (.resolved "/p/calc")
    | q => Packages.Tests.disk src lib "" q⟩
#guard Jobs.out (rebound "x:=ti.result_type_of(plus(1));if x!=6{spin()}") == Jobs.expected []
#guard (Jobs.sample (rebound "R::ti.result_type_of(plus(1));x:R=4")).isNone
#guard (Jobs.sample (rebound "x:ti.result_type_of(plus(1))=4")).isNone

-- The declaration context also applies to ordinary scalar constants.
def outer := "N::42\n"
#guard succeeds outer "A::N;N:=6;if A!=42 || N!=6{spin()}"
#guard succeeds outer "x:=A;N:=6;A::N;if x!=42 || N!=6{spin()}"
#guard openCase outer "N:=6;{A::N;x:=A}"
#guard succeeds outer "a:[K]int;K::N;N:=6;if len(a)!=42{spin()}"
#guard succeeds outer "a:[K]int;N:=6;K::N;if len(a)!=42 || N!=6{spin()}"
#guard openCase outer "N:=6;{a:[K]int;K::N}"
def imported (spec body : String) : Input :=
  ⟨"/p",["run"],[],[],disk (spec ++ "\n" ++ Jobs.helpers ++ slow ++ "main::proc(){" ++ body ++ "}") "" ProbeCases.stub⟩

def through (spec : String) (qualifier := "") :=
  imported ("import " ++ spec)
    ("R::" ++ qualifier ++ "result_type_of(plus(bottom())); x:R=3;if x!=3{spin()}")
#guard Jobs.out (through "\"thor:intrinsics\"" "intrinsics.") == Jobs.expected []
#guard Jobs.out (through "* \"thor:intrinsics\"") == Jobs.expected []
#guard Jobs.out (through "_ \"thor:intrinsics\" / result_type_of") == Jobs.expected []
#guard Jobs.out (through "k \"thor:intrinsics\" / result_type_of" "k.") == Jobs.expected []
#guard Jobs.out (through "k \"thor:intrinsics\" / result_type_of") == Jobs.expected []
#guard (Jobs.sample (through "k \"thor:intrinsics\"")).isNone
#guard (Jobs.sample (through "_ \"thor:intrinsics\" / result_type_of" "intrinsics.")).isNone
#guard Jobs.out (through "* \"thor:intrinsics\"" "intrinsics.") == Jobs.expected []
def importFailure (i : Input) (lo hi : Nat) :=
  (Jobs.error i).any fun c =>
    c.rule == "names-import" && c.phase == "check" && c.location == ("/p/main.thor",lo,hi)
#guard importFailure (through "_ \"thor:intrinsics\" / missing") 42 49
#guard importFailure (through "_ \"thor:intrinsics\" / result_type_of, result_type_of") 58 72
#guard (Jobs.sample (imported "import * \"thor:intrinsics\""
  "result_type_of:=2;R::result_type_of(plus(1));x:R=1")).isNone
#guard importFailure (imported "import * \"thor:intrinsics\"\nresult_type_of::1"
  "R::result_type_of(plus(1));x:R=1") 40 54
#guard Jobs.out (imported "import * \"thor:intrinsics\""
  "R::result_type_of(plus(1));result_type_of:=2;x:R=1;if x+result_type_of!=3{spin()}") == Jobs.expected []
end Production.Standard.General.Source.Raw.Tests.ProbeRunCases

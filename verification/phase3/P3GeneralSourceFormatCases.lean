import P3GeneralSourceImportCases
import P3GeneralSourceInterpolationCases

namespace Production.Standard.General.Source.Raw.Tests.FormatCases
open PartC RequestTests Process Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 16500000

def out (leaf : Option Leaf) : Option Flow.Answer := do
  let .executable r ← leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  Flow.finish 1600 q

def expected (chunks : List String) : Option Flow.Answer :=
  some ⟨chunks.map (fun x => Effect.io "stdout" (ThorFrontResolve.spelling x)),.returned [],⟨[],[],[],[],[],[]⟩⟩

def console := "import \"core:fmt\""
def sample (body : String) (uses := console) (cmd := "run") (extra := "") : Input :=
  files (uses ++ "\n" ++ extra ++ "\nspin::proc(){spin()}\nmain::proc(){" ++ body ++ "}") cmd

def execute (x : Input) := out ((Jobs.sample x).map Compile.Sample.leaf)

-- Check the native interface premise in isolation. The pages are the
-- actual caller's original files. No runtime body is supplied or hidden
-- here, and no claim about runtime package discovery follows from it.
def localView (x : Input) (actual := "/src/runtime/format") := do
  let base := Physical.effective x
  let w : ThorShipReads.World := fun
    | .binding "/src/runtime/format" => some (.resolved actual)
    | q => base q
  let i ← ThorShipReads.run w (Origins.prepare host (Origins.request x))
  let j := Requests.key (Reviewed.canonical i)
  let c := Packages.context host j
  let img ← config host j
  let fs ← parse {img with disk := j.entries} j.entries
  let lib ← nativeHeader w c fs .format
  return (j,Universe.mk fs (← catalogWith [lib] w c fs) [] [])

def via (x : Input) := do
  let (j,s) ← localView x
  return (← (Compile.interpret host j (some s)).sample 800 [] []).leaf

def support := "import f \"thor:format\"\n" ++ console
def display (call : String) (cmd := "run") (extra := "") (uses := support) :=
  sample ("x~:=" ++ call ++ ";fmt.println(x)") uses cmd extra

def showIt (call line : String) (cmd := "run") (extra := "") (uses := support) :=
  out (via (display call cmd extra uses)) == expected [line ++ "\n"]

def readme := "f.format(1234567, grouping=true)"

def trace (x : Input) := do
  let .executable r ← via x | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  BufferTraceCases.inspectWhere InterpolationCases.content 1500 q

def step := "step::proc(n:int)->int{fmt.print(n);return n}"
def doc := "x:=f.format(1234567,grouping=true);defer delete(x);fmt.println(x)"
def base := "f.format_spec(42,false,verb='x',precision= -1,plus=false,space=false,zero=false,alternate=false)"
def fwd := "f.format_plain(value=step(42),width=step(5))"
def rev := "f.format_plain(width=step(5),value=step(42))"
def openFmt (call : String) := (via (display call)).isNone

-- Default stdout. Check bytes written, including UTF-8 and LF, as well
-- as argument effects before emission and deferred statement order.
#guard execute (sample "fmt.println(42)") == expected ["42\n"]
#guard execute (sample "fmt.print(\"one\",true)") == expected ["one true"]
#guard execute (sample "fmt.print(f\"a{42}\")") == expected ["a42"]
#guard execute (sample "fmt.println()") == expected ["\n"]
#guard execute (sample "n:=fmt.println(\"é\");if n!=3{spin()}") == expected ["é\n"]
#guard execute (sample "println(5)" "import _ \"core:fmt\" / println") == expected ["5\n"]
#guard execute (sample "fmt.print(\"ok\")" console "build") == expected ["ok"]
#guard execute (sample "fmt.print(\"ok\")" console "vet") == expected ["ok"]
#guard execute (sample "n:=fmt.print(\"a\\nb\", `c`);if n!=5{spin()}") == expected ["a\nb c"]
#guard execute (sample "step(fmt.println(5))" console "run" step) == expected ["5\n","2"]
#guard execute (sample "defer fmt.println(1);fmt.println(2)") == expected ["2\n","1\n"]
#guard execute (sample "fmt.println(step(2),step(3))" console "run" step) == expected ["2","3","2 3\n"]
#guard execute (sample "fmt.println(f\"x {3}\",2)") == expected ["x 3 2\n"]
#guard execute (sample "s:=\"ok\";fmt.println(s,5)") == expected ["ok 5\n"]
#guard execute (sample "fmt.print(1);fmt.println(2,3)") == expected ["1","2 3\n"]
#guard execute (sample "fmt.print()") == expected [""]
#guard execute (sample "fmt.println(X)" console "run" "X::\"a\"") == expected ["a\n"]
#guard execute (sample "fmt.println(f\"{X}\")" console "run" "X::\"a\"") == expected ["a\n"]
#guard execute (sample "s:=\"x\";fmt.println(f\"{s}\")") == expected ["x\n"]
#guard execute (sample "fmt.println(\"quoted \\\"ok\\\"\")") == expected ["quoted \"ok\"\n"]
#guard execute (sample "fmt.println(f\"{3+2}\",f\"{4}\")") == expected ["5 4\n"]
#guard execute (sample "if true{fmt.print(42)}else{fmt.print(0)}") == expected ["42"]

-- Native and Thor callers select the same provider independently.
def mixed (cmd : String) : Input :=
  let main := "package main\nimport \"core:fmt\"\nmain::proc(){fmt.print(f\"{report(21)}\")}\n"
  let lib := "package main\nimport io \"core:fmt\"\nreport::proc(x:int)->int{return io.println(x*2)}\n"
  let disk : ThorShipReads.World := fun
    | .listing "/p" => some (.members ["main.thor","report.odin"])
    | .file "/p" "report.odin" => some (.data (ThorFrontResolve.spelling lib))
    | q => Packages.Tests.disk main "" "" q
  ⟨"/p",[cmd],[],[],disk⟩

#guard execute (mixed "build") == expected ["42\n","3"]
#guard execute (mixed "run") == expected ["42\n","3"]
#guard execute (mixed "vet") == expected ["42\n","3"]

-- Here the provider is an actual project package. Even the ordinary
-- installed directory cannot license replacing a body by its name.
def actual (custom : Bool) (key member : String) (result : Nat) : Input :=
  let lib := if custom then "/lib" else "/src/runtime"
  let packagePath := if key == "thor" then "format" else "fmt"
  let src := ImportCases.source ("import f \"" ++ key ++ ":" ++ packagePath ++ "\"")
    ("if f." ++ member ++ "(42)!=" ++ toString result ++ "{spin()}")
  let other := Packages.Tests.disk src "" ""
  let base := lib ++ "/" ++ packagePath
  let code := "package " ++ packagePath ++ "\n" ++ member ++ "::proc(x:int)->int{return x+1}\n"
  let disk : ThorShipReads.World := fun
    | .binding d => if d == base then some (.resolved d) else other (.binding d)
    | .listing d => if d == base then some (.members ["a.thor"]) else other (.listing d)
    | .file d n => if d == base && n == "a.thor" then some (.data (ThorFrontResolve.spelling code))
                    else other (.file d n)
    | q => other q
  let opts := if custom then ["-collection:" ++ key ++ "=" ++ lib] else []
  ⟨"/p","run"::opts,[],[],disk⟩

#guard execute (actual false "thor" "format" 43) == expected []
#guard execute (actual true "thor" "format" 43) == expected []
#guard execute (actual true "core" "println" 43) == expected []
#guard (localView (actual true "thor" "format" 43)).isNone
#guard (Jobs.sample (sample "fmt.println(42)" "import \"core:fmt\"" "run" "fmt::42")).isNone
#guard execute (sample "alias.println(42)" "import alias \"core:fmt\"") == expected ["42\n"]
#guard (Jobs.sample (sample "fmt.println(42)" "import _ \"core:fmt\" / println")).isNone
#guard (Jobs.sample (sample "fmt:=1;fmt.println(42)")).isNone
#guard execute (sample "if println(2)!=3{spin()}" "" "run" "println::proc(x:int)->int{return x+1}") == expected []
#guard (Jobs.sample (sample "fmt.print(42)" "import alias \"core:fmt\"")).isNone
#guard (Jobs.sample (sample "fmt.print(42)" "import * \"core:fmt\"")).isNone
#guard (localView (display readme) "/other/format").isNone
#guard (Jobs.sample (display readme)).isNone
#guard (via (sample "x~:=f.format(42)" "import _ \"thor:format\" / format")).isNone
-- A scalar shadow of a package name fails at the selector.
#guard (via (sample "f:=3;x~:=f.format(42)" support)).any fun
  | .invalid c [] => c == ⟨"check","program-odin",("/p/main.thor",98,106),[]⟩
  | _ => false

-- The README call and each overload use the same typed argument ports.
#guard out (via (sample doc support)) == expected ["1,234,567\n"]
#guard showIt base "2a"
#guard out (via (display rev "run" step)) == expected ["5","42","   42\n"]
#guard out (via (display fwd "run" step)) == expected ["42","5","   42\n"]
#guard showIt "format(1234,true)" "1,234" "vet" "" "import _ \"thor:format\" / format\nimport \"core:fmt\""
#guard showIt "f.format(\"x\",6,.Center,'_')" "__x___"
#guard showIt "f.format_plain(42,6,.Center,'-')" "--42--"
#guard showIt "f.format(42,width=4)" "  42"
#guard showIt "f.format(42, 2+2)" "  42"
#guard showIt "f.group_integer(-1234)" "-1,234"
#guard showIt "f.format_options(1234567, 1==1)" "1,234,567"
#guard showIt "f.format(1234567,grouping=GROUP)" "1,234,567" "build" "GROUP::true"
#guard showIt "f.format(value=1234,grouping=true,width=10)" "     1,234"
#guard showIt "f.format(f\"{4}{2}\",4)" "  42"
#guard showIt "f.format(\"hello\",7,.Left,'$')" "hello$$"
#guard showIt "f.format(\"a\\nb\")" "a\nb"
#guard showIt "f.format_plain(42, 6, .Right, '💡')" "💡💡💡💡42"
#guard showIt "f.format(true,4)" "true"
#guard showIt "f.format_plain(42,width=4,fill='!')" "!!42"
#guard showIt "f.format(width=4,value=42,grouping=true)" "  42"
#guard showIt "f.format(12345, false)" "12345"
#guard showIt "f.format_options(12,true,align=.Center,width=6,fill='*')" "**12**"
#guard showIt "f.format_spec(42,false,verb='d',precision= -1,plus=true,space=false,zero=true,alternate=false,width=5)" "+0042"
#guard showIt "f.format_spec(42,false,verb='x',precision= -1,plus=false,space=false,zero=true,alternate=true,width=6)" "0x002a"
#guard showIt "f.format(42)" "42" "vet"
#guard showIt "f.format(42)" "42" "build"

-- Only the final helper result is caller-owned. Reads take place after
-- all actuals, even if a later argument released the earlier backing.
#guard trace (display "f.format(f\"abc\",5)") == some ([3,5],.clean)
#guard trace (display "f.format(f!\"abc\",5)") == some ([5],.left 1)
#guard trace (sample "x:=f.format(42)" support) == some ([],.left 1)
#guard trace (sample "n:=-1;x~:=f.format(42,n)" support) == some ([],.trapped "width" 0)
#guard trace (sample "x~:=f.format_plain(42,-1)" support) == some ([],.trapped "width" 0)
#guard trace (sample "x:=f.format(42);delete(x);fmt.println(x)" support) == some ([2],.fault "read")
#guard trace (sample "s:=f\"hi\";t:=f.format(s);delete(s);fmt.println(t);delete(t)" support) == some ([2,2],.clean)
#guard trace (sample "s:=f\"hi\";t:=f.format(s);delete(t);fmt.println(s);delete(s)" support) == some ([2,2],.clean)
#guard trace (sample "fmt.println(f.format(42))" support) == some ([],.left 1)
#guard trace (sample "fmt.println(f\"{42}\")" support) == some ([2],.clean)
#guard trace (sample "fmt.print(f!\"{42}\")" support) == some ([],.left 1)
#guard trace (sample "v:=f\"earlier\";s~:=f.format(v,width=freed(v))" support "run" "freed::proc(s:string)->int{delete(s);return 0}") == some ([7],.fault "read")
#guard trace (sample "v:=f\"earlier\";s~:=f.format(width=freed(v),value=v)" support "run" "freed::proc(s:string)->int{delete(s);return 0}") == some ([7],.fault "read")
#guard trace (sample "v:=f\"earlier\";s~:=f.format(width=width(),value=v);delete(v)" support "run" "width::proc()->int{return 10}") == some ([7,10],.clean)

-- Unsupported signatures and permissions cannot establish success.
#guard openFmt "f.format(42,grouping=1)"
#guard openFmt "f.format(42,width=true)"
#guard openFmt "f.group_integer(true)"
#guard openFmt "f.format(42,1,width=2)"
#guard (via (sample "g:=true;x~:=f.format(42,g)" support)).isNone
#guard (via (sample "" support "run" "foo::fn()->int{x~:=f.format(42);return len(x)}")).isNone
#guard (Jobs.error (sample "" console "run" "foo::fn()->int{return fmt.println(42)}")).any
  (fun c => c.rule == "pure-io")
#guard (Jobs.sample (sample "" console "run" "foo::proc \"contextless\" (){fmt.println(42)}")).isNone
#guard (via (sample "" support "run" "foo::proc \"contextless\" (){x~:=f.format(42)}")).isNone
#guard (Jobs.sample (sample "fmt.println(text=1)")).isNone
#guard execute (sample "fmt.println(42,sep=\"\")") == expected ["42\n"]
#guard (Jobs.sample (sample "fmt.println(true)" console "run" "@(no_alloc) test::proc(){fmt.print(1)}")).isNone
#guard (via (sample "" support "vet" "@(no_alloc) test::proc(){x~:=f.format(42)}")).any fun
  | .invalid c [] => c.rule == "attr-no-alloc"
  | _ => false
#guard openFmt "f.format(true,grouping=true)"
#guard openFmt "f.format(\"A\",true)"
#guard openFmt "f.format(width=3,42)"
#guard openFmt "f.format(42,align=.Bad)"
#guard openFmt "f.format(42,fill=\"!\")"
#guard openFmt "f.format(42,allocator=1)"
#guard openFmt "f.format(42,false,grouping=true)"
#guard openFmt "f.group_integer(123,1)"
#guard openFmt "f.format_options(42)"
#guard openFmt "f.format_plain(42,true)"
#guard openFmt "f.format_spec(42,true)"
#guard openFmt "f.format(width=3)"
#guard openFmt "f.format()"
#guard (via (sample "" support "run" "foo::proc \"contextless\" ()->int{return len(f.format(42))}")).isNone
#guard (via (display "f.format(42, width=1,width=2)")).isNone
#guard (via (display "f.format_spec(42,true,verb='x',precision= -1,plus=false,space=false,zero=false,alternate=false)")).isNone

-- Rendering a field can have effects even when no output allocation
-- is necessary. A width that adds padding still creates a fresh owner.
def silent := "empty::proc()->string{fmt.print(1);return \"\"}"
#guard ["build","run","vet"].all fun cmd =>
  execute (sample "fmt.println(f\"{empty()}\")" console cmd silent) == expected ["1","\n"]
#guard trace (sample "s:=f.format(\"\")" support) == some ([],.clean)
#guard trace (sample "s~:=f.format(\"\",allocator=context.allocator)" support) == some ([],.clean)
#guard trace (sample "s~:=f.format(\"\",width=1)" support) == some ([1],.clean)
#guard out (via (display "f.format(empty())" "run" silent)) == expected ["1","\n"]
#guard trace (sample "s:=f.format(\"\");delete(s);fmt.println(s)" support) == some ([],.clean)

-- An explicit reference to the current allocator has the same result
-- and lifetime as omission. Retain the slot before the format_spec verb.
#guard showIt "f.format(42,allocator=context.allocator)" "42"
#guard showIt "f.format(value=42,allocator=(context.allocator),width=4)" "  42" "build"
#guard showIt "f.format(1234,true,5,.Right,' ',context.allocator)" "1,234" "vet"
#guard showIt "f.group_integer(-1234,context.allocator)" "-1,234"
#guard showIt "f.format_plain(42,5,.Left,'_',context.allocator)" "42___" "build"
#guard showIt "f.format_options(12345,true,allocator=context.allocator)" "12,345" "vet"
#guard showIt "f.format_spec(42,false,0,.Right,' ',context.allocator,'x',-1,false,false,false,false)" "2a"
#guard showIt "f.format_spec(42,false,verb='d',precision= -1,plus=true,space=false,zero=false,alternate=false,allocator=context.allocator)" "+42" "build"
#guard out (via (display "f.format_plain(width=step(5),allocator=context.allocator,value=step(42))"
  "run" step)) == expected ["5","42","   42\n"]
#guard trace (display "f.format(f\"abc\",5,allocator=context.allocator)") == some ([3,5],.clean)
#guard trace (sample "v:=f.format(42,allocator=context.allocator)" support) == some ([],.left 1)
#guard out (via (sample "v~:=f.format(42);fmt.println(v,true,sep=\"|\")" support)) == expected ["42|true\n"]
#guard execute (actual true "core" "eprintln" 43) == expected []
#guard openFmt "f.format(42,allocator=context.temp_allocator)"
#guard openFmt "f.format(42,allocator=other.allocator)"
#guard openFmt "f.format(42,allocator=factory())"
#guard openFmt "f.group_integer(42,allocator=context.allocator,allocator=context.allocator)"
#guard openFmt "f.format_plain(42,context.allocator)"
#guard openFmt "f.format_spec(42,false,0,.Right,' ','x',-1,false,false,false,false)"
#guard openFmt "f.format_spec(42,false,0,.Right,' ',context.temp_allocator,'x',-1,false,false,false,false)"
#guard openFmt "f.format(42,allocator=context.allocator,3)"
#guard (via (sample "" support "vet" "@(no_alloc) test::proc(){fmt.print(1,2,sep=f.format(42))}")).any fun
  | .invalid c [] => c.rule == "attr-no-alloc"
  | _ => false

-- Optional arguments can have effects even with no gap or no flush.
-- All of them run before printing. Only the delivered values are
-- interspersed, including a single source expression with two results.
def formatInputs :=
  "both::proc()->(int,int){fmt.print(\"B\");return 1,2}\n" ++
  "sep::proc()->string{fmt.print(\"S\");return \"|\"}\n" ++
  "emit::proc()->bool{fmt.print(\"F\");return true}"
def naming (body : String) (cmd := "run") :=
  execute (sample body console cmd formatInputs)
#guard naming "fmt.println(both(),flush=emit(),sep=sep())" == expected ["B","F","S","1|2\n"]
#guard naming "fmt.println(both(),sep=sep(),flush=emit())" == expected ["B","S","F","1|2\n"]
#guard naming "fmt.print(42,sep=sep())" == expected ["S","42"]
#guard naming "fmt.println(sep=sep())" == expected ["S","\n"]
#guard naming "fmt.println(both(),sep=\"-\")" "build" == expected ["B","1-2\n"]
#guard naming "fmt.println(both(),sep=\"-\")" "vet" == expected ["B","1-2\n"]
#guard execute (sample "n:=fmt.println(1,true,3,sep=\"é\");if n!=11{spin()}") == expected ["1étrueé3\n"]
#guard execute (sample "fmt.print(1,2,3,sep=\"\")") == expected ["123"]
#guard execute (sample "fmt.println(1,2,sep=f\"x{3}\")") == expected ["1x32\n"]
#guard execute (sample "fmt.print(1,2,sep=\"/\")" "import fmt \"core:fmt\" / print") == expected ["1/2"]
#guard execute (sample "n:=fmt.println(1,2,sep=\"/\",flush=false);fmt.print(n)") == expected ["4"]
#guard execute (sample "fmt.eprint(42,sep=\":\");fmt.println(7);fmt.eprintln(1,2,sep=\"|\")") ==
  some ⟨[.io "stderr" [52,50],.io "stdout" [55,10],.io "stderr" [49,124,50,10]],
    .returned [],⟨[],[],[],[],[],[]⟩⟩
#guard execute (sample "eprintln(true)" "import _ \"core:fmt\" / eprintln") ==
  some ⟨[.io "stderr" [116,114,117,101,10]],.returned [],⟨[],[],[],[],[],[]⟩⟩

-- The local buffer flushes only on overflow or an explicit final flush.
def counts (sizes : List Nat) (flush := false) :=
  let r := Slot.Print.deliver flush (sizes.map fun n => List.replicate n 65)
  (r.written.length,r.count)
#guard counts [1024] == (0,1024)
#guard counts [1024,1] == (1024,1025)
#guard counts [1023,1,1] == (1024,1025)
#guard counts [1025] == (1025,1025)
#guard counts [1,2047] == (1024,2048)
#guard counts [1,2048] == (2049,2049)
#guard counts [1,2047] true == (2048,2048)
#guard (Slot.Print.deliver false [List.replicate 1023 65,[66,67]]).written ==
  List.replicate 1023 65 ++ [66]

-- Unresolved options cannot silently fall back to positional printing.
#guard (Jobs.sample (sample "fmt.print(1,sep=2)")).isNone
#guard (Jobs.sample (sample "fmt.print(1,flush=\"no\")")).isNone
#guard (Jobs.sample (sample "fmt.print(1,sep=\"\",sep=\"-\")")).isNone
#guard (Jobs.sample (sample "fmt.print(sep=\":\",1)")).isNone
#guard (Jobs.sample (sample "fmt.print(1,flush=true,flush=false)")).isNone
#guard (Jobs.sample (sample "fmt.print(1,unknown=true)")).isNone

-- Host eligibility follows the selected service and the reachable
-- specialized bodies. Sending no bytes is still an I/O operation.
def ioDecl := "import \"core:fmt\"\n" ++
    "writer::proc()->int{return fmt.println(42,flush=false)}\n" ++
    "outer::proc()->int{return writer()}\n" ++
    "ident::proc(x:int)->int{return x}\n" ++
    "quiet::proc()->int{return 3}\n"
def ioSource (body : String) (cmd := "run") (flags : List String := [])
    (decl := ioDecl) :=
  files (decl ++ "main::proc(){" ++ body ++ "}") cmd "" "" flags
def ioDenied (x : Input) :=
  (Jobs.sample x).any fun j => j.calls.isEmpty && j.log.isEmpty &&
    match j.leaf with
    | .invalid c [] => c.phase == "check" && c.rule == "host-io" &&
        c.location.1 == "/p/main.thor"
    | _ => false
#guard ["build","run","vet"].all fun cmd =>
  ioDenied (ioSource "n:=#run outer()" cmd) && ioDenied (ioSource "n:=#run fmt.print()" cmd)
#guard ioDenied (ioSource "n:=#run fmt.eprintln(1,2,sep=\"\")")
#guard ioDenied (ioSource "n:=#run ident(fmt.print(3))")
#guard ioDenied (ioSource "n:=#run ident(outer())")
#guard ioDenied (ioSource "n:=#run writer()" "run" Jobs.over)
#guard ioDenied (ioSource "n:=#run fmt.println(5,flush=false)" "build" Jobs.aggressive)
#guard ioDenied (ioSource "a:=false;if a{n:=#run outer()}")
#guard ioDenied (ioSource "n:=#run noisy()" "run" []
  (ioDecl ++ "noisy::proc()->int{defer fmt.print(4);return 1}\n"))
#guard ioDenied (ioSource "n:=#run noisy()" "run" []
  (ioDecl ++ "noisy::proc()->int{if false{fmt.print(4)};return 1}\n"))
#guard ioDenied (ioSource "n:=#run eprintln(4)" "vet" [] "import _ \"core:fmt\" / eprintln\n")
#guard ioDenied (ioSource "" "build" [] (ioDecl ++ "N :: #run outer()\n"))
#guard Jobs.out (ioSource "if false{n:=#run fmt.print(5)}") == Jobs.expected []
#guard Jobs.out (ioSource "b:=true || #run outer()==1") == Jobs.expected []
#guard Jobs.out (ioSource "n:=#run quiet()") == Jobs.expected [3]
#guard Jobs.out (ioSource "n:=#run println(4)" "run" []
    "println::proc(v:int)->int{return v+1}\n") == Jobs.expected [5]
#guard [Jobs.aggressive,Jobs.over].all fun flags =>
  let x := ioSource "n:=outer()" "run" flags
  (Jobs.sample x).any (·.calls.isEmpty) && execute x == expected []
#guard [Jobs.aggressive,Jobs.over].all fun flags =>
  let x := ioSource "n:=ident(fmt.print(3))" "run" flags
  (Jobs.sample x).any (·.calls.isEmpty) && execute x == expected ["3"]
#guard [Jobs.aggressive,Jobs.over].all fun flags =>
  let x := ioSource "n:=top()" "run" flags
    (ioDecl ++ "top::proc()->int{fmt.print(4);return 7}\n")
  (Jobs.sample x).any (·.calls.isEmpty) && execute x == expected ["4"]

#guard (Jobs.error (ioSource "n:=#run ident(#runtime writer())")).any
  (fun c => c.rule == "phase-run")
#guard ioDenied (ioSource "n:=#run ident(#runtime writer())" "run" Jobs.over)
#guard ioDenied (ioSource "n:=#run fmt.print(#runtime quiet())")

-- Diagnostic points to the call expression in the selected callee.
-- Keep the demand site distinct from the cause.
#guard (Jobs.error (ioSource "n:=#run outer()")).any fun c =>
  c.location == ("/p/main.thor",58,85)
#guard (Jobs.error (ioSource "n:=#run fmt.print()")).any fun c =>
  c.location == ("/p/main.thor",207,218)
#guard ioDenied (ioSource "" "build" [] (ioDecl ++ "N :: #run fmt.print(3)\n"))
#guard ioDenied (ioSource "n:=#run f(7)" "run" []
   (ioDecl ++ "f::proc(v:$T)->int{fmt.print(v);return 1}\n"))
#guard Jobs.out (ioSource "if false{n:=#run outer()}") == Jobs.expected []
#guard Jobs.out (ioSource "b:=true || #run fmt.print(2)==2") == Jobs.expected []
#guard (Jobs.error (ioSource "" "run" []
   (ioDecl ++ "bad::fn()->int{return outer()}\n"))).any fun c =>
  c.rule == "pure-io" && c.location == ("/p/main.thor",58,85)
#guard (Jobs.error (ioSource "" "run" []
   (ioDecl ++ "bad::fn()->int{return fmt.eprint(1,flush=false)}\n"))).any fun c =>
  c.rule == "pure-io"
#guard execute (ioSource "n:=clean()" "run" []
   (ioDecl ++ "clean::fn()->int{return 2}\n")) == expected []

end Production.Standard.General.Source.Raw.Tests.FormatCases

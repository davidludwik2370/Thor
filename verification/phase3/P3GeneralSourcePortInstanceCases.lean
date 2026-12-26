import P3GeneralSourceQueryInstanceCases

namespace Production.Standard.General.Source.Raw.Tests.PortInstanceCases
open PartC RequestTests ProbeRunCases
open PortCases (providers arrow weakArrow loss)
open InstanceCases (tally)
open ExaminedCases (ask)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 30000000

-- Test the source judgment, independently of the current implementation.
-- The receiver has an unrelated polymorphic argument. It cannot erase
-- a callback's permission requirement or turn a slot into a declaration.
def use := providers ++
  "use::proc(x:$T,a:[]int,read:proc(#ro a:[]int)->int)->int{return read(a)}\n"
def call (who : String) := "use(read=" ++ who ++ ",x=1,a=v)"
def start := "a:=[42];v:>a[:];"
def run (who : String) (before := "") :=
  start ++ before ++ "if " ++ call who ++ "!=42{spin()}"
def query (who : String) (before := "") :=
  start ++ before ++ "n:" ++ ask (call who) ++ "=42;if n!=42{spin()}"
def bad := some ("put","a")
#guard succeeds use (run "peek")
#guard succeeds use (run "peek") "run"
#guard succeeds use (run "peek") "vet"
#guard succeeds use (query "peek")
#guard loss use (run "put") == bad
#guard loss use (run "put") "run" == bad
#guard loss use (run "put") "vet" == bad
#guard loss use (query "put") == bad
#guard loss use (query "put") "vet" == bad
#guard loss (use.replace "return read(a)" "return 42") (run "put") == bad
#guard loss use (start ++ "x:=use(1,v,put)") == bad
#guard succeeds (use.replace "x:$T" "$T:typeid,x:T")
  (start ++ "if use(int,1,v,peek)!=42{spin()}") "run"
#guard loss (use.replace "x:$T" "$T:typeid,x:T")
  (start ++ "n:" ++ ask "use(int,1,v,put)" ++ "=42") == bad

-- An immutable alias may borrow a fixed declaration's proof. A
-- variable can forward only the promises of its current interface.
def slot := "g:" ++ arrow ++ "=peek;"
def weak := some ("g","g")
#guard succeeds use (run "h" "g:>peek;h:>g;") "run"
#guard loss use (run "h" "g:>put;h:>g;") == some ("h","a")
#guard loss use (run "g" "g:=peek;") == weak
#guard loss use (query "g" "g:=peek;") == weak
#guard loss use (query "g" "g:>put;") == some ("g","a")
#guard succeeds use (run "g" slot)
#guard succeeds use (query "g" slot)
#guard succeeds use (query "g" ("g:" ++ arrow ++ "=nil;")) "run"
#guard loss use (run "h" (slot ++ "h:" ++ weakArrow ++ "=g;")) == some ("h","h")
def switched := use ++ "other::proc(a:[]int)->int{return a[0]+1}\n"
def change := run "g" slot ++ ";g=other;if use(1,v,g)!=43{spin()}"
#guard succeeds switched change "run"
#guard tally switched change == some 1
#guard tally use (run "g" slot ++ ";n:=use(1,v,peek)") == some 2

-- A callee's result type, not its current implementation, sets the
-- promised access. Inspecting the result must never execute the callee.
def producer (ty : String) (body := "return peek") := use ++
  "get::proc()->" ++ ty ++ "{" ++ body ++ "}\n"
def missing := some ("get()","get")
#guard succeeds (producer arrow) (run "get()") "run"
#guard succeeds (producer arrow "spin();return peek") (query "get()") "run"
#guard loss (producer weakArrow) (run "get()") == missing
#guard loss (producer weakArrow) (query "get()") == missing
#guard loss (producer arrow "return put") (run "get()") == bad
def forward := use ++ "take::proc(x:" ++ arrow ++ ")->" ++ arrow ++ "{return x}\n"
#guard succeeds forward (run "take(peek)") "run"
#guard loss forward (query "take(put)") == bad

-- No runtime representation participates in a package type or
-- a hoisted local type. Even a dormant header owes a closed port.
def src := use ++ "empty::proc()->[]int{a:[]int;return a}\n"
def alias (who : String) (x := "1") :=
  ask ("use(read=" ++ who ++ ",a=empty(),x=" ++ x ++ ")")
def declaration (who : String) := "R::" ++ alias who
def checkR := "n:R=42;if n!=42{spin()}"
#guard succeeds (src ++ declaration "peek") checkR "run"
#guard loss (src ++ declaration "put") "" == bad
#guard loss (src ++ declaration "put") "" "vet" == bad
#guard succeeds src ("g:>peek;{" ++ declaration "g" ++ ";" ++ checkR ++ "}")
#guard loss src ("g:>put;{" ++ declaration "g" ++ "}") == some ("g","a")
#guard loss src ("g:=peek;{" ++ declaration "g" ++ "}") == weak
#guard succeeds (producer arrow ++ "R::" ++ ask "use(1,temp(),get())" ++
  "\ntemp::proc()->[]int{a:[]int;return a}") checkR
#guard loss (producer weakArrow ++ "R::" ++ ask "use(1,temp(),get())" ++
  "\ntemp::proc()->[]int{a:[]int;return a}") "" == missing
def dormant (who : String) (x := "1") :=
  src ++ "check::proc(x:$U,v:" ++ alias who x ++ ")->U{return x}\n"
#guard loss (dormant "put") "" == bad
#guard loss (dormant "put" "x") "" == bad
#guard loss (dormant "put") "v:=check(1,42)" == bad
#guard succeeds (dormant "peek") "v:=check(1,42)"
#guard succeeds (dormant "peek" "x") "v:=check(true,42)"
def branch (b : String) := (dormant "put").replace (alias "put")
  (ask ("plus(use(read=put,a=empty(),x=1) when " ++ b ++ " else 1)"))
#guard succeeds (branch "false") (run "peek" ++ ";w:=check(true,1)")
#guard loss (branch "true") (run "peek" ++ ";w:=check(true,1)") == bad

-- Specializing on an actual procedure does not turn the receiver's
-- value parameter into a constant. Parentheses, static choices, type
-- aliases and dependent result types must all preserve that fact.
def wrap (ty body : String) (result := "int") := use ++
  "wrap::proc(x:$T,a:[]int,read:" ++ ty ++ ")->" ++ result ++ "{" ++ body ++ "}\n"
def relay := "a:=[42];if wrap(1,a[:],peek)!=42{spin()}"
def direct := "return use(x,a,read)"
def question := ask "use(x,a,read)"
def explicit := "v:" ++ question ++ "=42;return v"
def hoisted := "V::" ++ question ++ ";v:V=42;return v"
def conditional := hoisted.replace "a,read" "a,(read when true else peek)"
def denied := some ("read","read")
#guard succeeds (wrap arrow direct) relay "run"
#guard succeeds (wrap arrow explicit) relay
#guard succeeds (wrap arrow hoisted) relay
#guard succeeds (wrap arrow "return 42" question) relay
-- The callee's type binder is independent of the caller's parameter.
def renamed := ((wrap arrow "return 42" question).replace StoredCases.writer "").replace
  "use::proc(x:$T" "use::proc(x:$U"
#guard succeeds renamed relay
#guard succeeds renamed relay "run"
#guard succeeds renamed relay "vet"
#guard loss (wrap weakArrow direct) relay == denied
#guard loss (wrap weakArrow explicit) relay == denied
#guard loss (wrap weakArrow hoisted) relay == denied
#guard loss (wrap weakArrow conditional) relay == some ("(read when true else peek)","read")
#guard succeeds (wrap weakArrow (conditional.replace "true" "false")) relay
#guard loss (wrap weakArrow "return 42" question) relay == denied
#guard loss (wrap "$F" direct) relay == denied
#guard loss (wrap "$F" explicit) relay == denied
#guard loss (wrap "$F" hoisted) relay == denied
#guard loss (wrap "$F" "return 42" question) relay == denied

-- The interface alone selects a unique member. Check its body at the
-- written group reference. Do not rank candidates by their effects.
def family (who : String) := "number::proc(a:int)->int{return a}\n" ++
  "selected::proc{" ++ who ++ ",number}\n"
def groupBad := some ("selected","a")
#guard succeeds (use ++ family "peek") (run "selected") "run"
#guard succeeds (use ++ family "peek") (query "selected")
#guard loss (use ++ family "put") (run "selected") == groupBad
#guard loss (use ++ family "put") (run "selected") "vet" == groupBad
#guard loss (use ++ family "put") (query "selected") == groupBad
def repro := (use.replace StoredCases.reader "") ++ family "put"
def reproduction := "a:=[42];v:=use(1,a[:],selected);_=v"
#guard loss repro reproduction == groupBad
#guard loss repro reproduction "run" == groupBad
#guard loss repro reproduction "vet" == groupBad
#guard loss repro (reproduction.replace "selected" "put") == bad
#guard loss (use ++ (family "put").replace "put,number" "number,put") (run "selected") == groupBad
#guard loss (src ++ family "put" ++ declaration "selected") "" == groupBad
#guard loss (dormant "selected" "x" ++ family "put") "" == groupBad
#guard succeeds (PortCases.useReader ++ family "peek") (PortCases.useVia "" "selected")
#guard loss (PortCases.useReader ++ family "put") (PortCases.useVia "" "selected") == groupBad
#guard succeeds (providers ++ family "peek") ("f:" ++ arrow ++ "=selected;_=f")
#guard loss (providers ++ family "put") ("f:" ++ arrow ++ "=selected;_=f") == groupBad

-- Never select by the body. The same-signature pair is not a legal
-- group. A shape mismatch cannot establish a read-only error either.
#guard openCase (use ++ "selected::proc{peek,put}\n") (run "selected")
#guard openCase (use.replace "a:[]int)->int)->int" "a:[]int)->bool)->int" ++
  family "put") (run "selected")
#guard succeeds (use ++ (family "peek").replace "peek,number" "number,peek")
  (run "selected") "run"
#guard succeeds (src ++ family "peek" ++ declaration "selected") checkR "run"
#guard succeeds (use ++ family "peek") (run "selected" ++ ";n:=use(1,v,peek)")
#guard tally (use ++ family "peek") (run "selected" ++ ";n:=use(1,v,peek)") == some 1


end Production.Standard.General.Source.Raw.Tests.PortInstanceCases

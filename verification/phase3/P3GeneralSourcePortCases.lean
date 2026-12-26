import P3GeneralSourceProviderCases
namespace Production.Standard.General.Source.Raw.Tests.PortCases
open PartC RequestTests Request ProbeRunCases StoredCases ProviderCases
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000
def marked := reader.replace "a:[]" "#ro a:[]"
def receiver := "f:proc(#ro a:[]int)->int=peek"
def providers := reader ++ writer
def writable := receiver.replace "#ro" "#mut"
def writerSlot := receiver.replace "peek" "put"
def rejects (src code : String) (cmd := "build") :=
  (Jobs.error (input src code cmd)).any (·.rule == "binding-slice")

-- An explicit #ro interface can be implemented by a declared or
-- inferred reader. A sibling writer cannot discredit a known reader.
#guard ok (frozen receiver) marked
#guard ok loan marked
#guard ok (frozen receiver) providers
#guard ok (frozen receiver) providers "run"
#guard ok (frozen receiver) providers "vet"
#guard rejects providers writerSlot
#guard rejects providers writerSlot "run"
#guard rejects providers writerSlot "vet"
#guard rejects providers (frozen writerSlot)
#guard rejects providers (receiver ++ ";f=put")
#guard rejects providers (writerSlot ++ ";f=peek")
#guard rejects providers (frozen writable)
#guard ok ((frozen writable).replace "f(v)" "f(a[:])") providers

-- Inspect the selected procedure even if the slot is never read.
def forwarded := providers ++ "relay::proc(a:[]int)->int{return put(a)}\n"
def relayed := receiver.replace "peek" "relay"
#guard rejects forwarded relayed
#guard ok (frozen relayed) (forwarded.replace "return put(a)" "return peek(a)")
#guard rejects (reader.replace "a:[]" "#mut a:[]") receiver
#guard rejects (writer.replace "a[0]=1;" "b:=a[:];b[0]=1;") writerSlot

-- A copied interface can retain the promise or forget it. Copying
-- from an unconstrained variable cannot introduce a new promise.
#guard ok (frozen (receiver ++ ";g:=f;f=g")) providers
def forget := receiver ++ ";g:proc(a:[]int)->int=f"
#guard ok ("a:=[42];" ++ forget ++ ";if g(a[:])!=42{spin()}") providers
#guard rejects providers ("a:=[42];v:>a[:];" ++ forget ++ ";_=g(v)")
#guard rejects providers ("g:=put;" ++ writerSlot.replace "=put" "=g")
#guard rejects providers ("g:=peek;" ++ receiver.replace "=peek" "=g")
#guard rejects providers (receiver ++ ";g:=put;f=g")
#guard rejects providers (receiver ++ ";g:=peek;f=g")

-- The return takes its access from the actual port it aliases.
def tail := "tail::proc(a:[]int)->[]int{return a[:]}\n"
def borrow := "a:=[42];f:proc(#ro a:[]int)->[]int=tail;"
#guard rejects tail (borrow ++ "w:=f(a[:]);w[0]=0")
#guard ok (borrow ++ "w:>f(a[:]);if w[0]!=42{spin()}") tail
#guard ok (borrow.replace "#ro " "" ++ "w:=f(a[:]);w[0]=0") tail

-- Labels and permission belong to the receiving interface. A type
-- query must require the same labels but does not read a nil target.
def query := "a:=[42];v:>a[:];f:proc(#ro item:[]int)->int=nil;" ++
  "x:ti.result_type_of(f(item=v))=42;if x!=42{spin()}"
#guard ok query providers
#guard calls providers query == some []
#guard ok (query ++ ";f=peek;if f(item=v)!=42{spin()}") providers
#guard calls providers (query ++ ";f=peek;if f(item=v)!=42{spin()}") == some [true]
#guard InstanceCases.tally providers (query.replace "item=v" "a=v") == none

-- Demands are per input. A write to the second input is allowed
-- only if the slot promised read access on the first alone.
def two := "transfer::proc(x:[]int,y:[]int)->int{y[0]=x[0];return y[0]}\n"
def pairSlot := "f:proc(#ro src:[]int,#mut dst:[]int)->int=transfer"
def call := "a:=[42];v:>a[:];b:=[0];" ++ pairSlot ++
  ";if f(dst=b[:],src=v)!=42 || b[0]!=42{spin()}"
#guard ok call two
#guard rejects two (call.replace "dst=b[:]" "dst=v")
#guard rejects two (pairSlot.replace "#mut" "#ro")
#guard rejects two (pairSlot.replace "#ro src" "#mut src" |>.replace "#mut dst" "#ro dst")


-- Switching to a named callback argument must not drop the permission
-- that applies in the corresponding positional call.
def through (args : String) := "a:=[42];v:>a[:];b:=[0];" ++ pairSlot ++ ";n:=f(" ++ args ++ ")"
#guard rejects two (through "b[:],v")
#guard rejects two (through "src=b[:],dst=v")
#guard rejects two (through "dst=v,src=b[:]")
#guard rejects two (through "dst=v,src=b[:]") "vet"
#guard ok (through "v,b[:]") two
#guard ok (through "src=v,dst=b[:]") two
#guard ok (through "dst=b[:],src=v") two
#guard rejects two "a:=[42];v:>a[:];b:=[0];n:=transfer(y=v,x=b[:])"


-- The same value conversion appears under assignments, actuals and
-- results. Keep both the original expression and the source of the
-- missing permission. Slice byte ranges in the original file.
def loss (src code : String) (cmd := "build") : Option (String × String) := do
  let e ← Jobs.error (input src code cmd)
  guard (e.rule == "binding-slice")
  let [other] := e.related | none
  let text := ("package main\n" ++ ProbeCases.ti ++ Jobs.helpers ++ src ++
    "\nmain :: proc() {" ++ code ++ "}\n").toUTF8
  let read := fun (p : Site) => do
    guard (p.1 == "/p/main.thor")
    String.fromUTF8? (text.extract p.2.1 p.2.2)
  return (← read e.location,← read other)

def requireReader := "f:proc(#ro a:[]int)->int="
def weaker := "g:=peek;" ++ requireReader ++ "g"
#guard loss providers weaker == some ("g","g")
#guard loss providers weaker "run" == some ("g","g")
#guard loss providers weaker "vet" == some ("g","g")
#guard loss providers ("g:=peek;h:>g;" ++ requireReader ++ "h") == some ("h","g")
#guard loss providers ("g:>peek;h:=g;" ++ requireReader ++ "h") == some ("h","h")
#guard loss providers ("g:=peek;" ++ receiver ++ ";f,g=g,f") == some ("g","g")
#guard loss providers ("g:proc(a:[]int)->int=nil;" ++ requireReader ++ "g") == some ("g","g")
#guard ok (frozen ("g:>peek;h:>g;" ++ requireReader ++ "h")) providers
#guard loss providers ("g:>put;h:>g;" ++ requireReader ++ "h") == some ("h","a")
#guard ok (frozen ("g,h:>put,peek;" ++ requireReader ++ "h")) providers
#guard rejects providers ("g,h:>put,peek;" ++ requireReader ++ "g")
#guard ok (frozen ("_,h:>put,peek;" ++ requireReader ++ "h")) providers
#guard ok (frozen ("g:>peek;" ++ requireReader ++ "nil;f=g")) providers
#guard ok ("g:>put;{g:>peek;" ++ requireReader ++ "g}") providers
#guard rejects providers ("g:>peek;{g:>put;" ++ requireReader ++ "g}")
#guard rejects providers ("g:>peek;{" ++ weaker ++ "}")

def useReader := providers ++
  "use::proc(a:[]int,read:proc(#ro a:[]int)->int)->int{return read(a)}\n"
def useVia (before actual : String) :=
  "a:=[42];v:>a[:];" ++ before ++ "if use(read=" ++ actual ++ ",a=v)!=42{spin()}"
#guard ok (useVia "" "peek") useReader
#guard ok (useVia "g:>peek;" "g") useReader
#guard ok (useVia (receiver ++ ";") "f") useReader
#guard loss useReader (useVia "" "put") == some ("put","a")
#guard loss useReader (useVia "g:>put;" "g") == some ("g","a")
#guard loss useReader (useVia "g:=peek;" "g") == some ("g","g")
#guard loss useReader "a:=[42];g:=peek;n:=use(a[:],g)" == some ("g","g")
#guard loss useReader "a:=[42];g:=peek;n:=use(read=g,a=a[:])" == some ("g","g")
#guard loss useReader "a:=[42];g:=peek;if use(a[:],g)!=42{spin()}" == some ("g","g")

def arrow := "proc(#ro a:[]int)->int"
def weakArrow := "proc(a:[]int)->int"
def get (ty body : String) := providers ++ "get::proc()->" ++ ty ++ "{" ++ body ++ "}\n"
def demand := requireReader ++ "get()"
#guard ok (frozen demand) (get arrow "return peek")
#guard loss (get arrow "return put") demand == some ("put","a")
#guard ok (frozen demand) (get arrow "g:>peek;return g")
#guard loss (get arrow "g:=peek;return g") demand == some ("g","g")
#guard ok (frozen demand) (get ("(cb:" ++ arrow ++ ")") "g:>peek;cb=g;return")
#guard loss (get ("(cb:" ++ arrow ++ ")") "g:=peek;cb=g;return") demand == some ("g","g")
#guard loss (get weakArrow "return peek") demand == some ("get()","get")
#guard loss (get weakArrow "return put") demand == some ("get()","get")
#guard ok ("f:" ++ weakArrow ++ "=get();a:=[42];if f(a[:])!=42{spin()}") (get arrow "return peek")

-- Evaluate one producer, then compare the results position by position.
def packed (ty who : String) := get ("(int," ++ ty ++ ")") ("return 42," ++ who)
def unpack := receiver ++ ";n:=0;n,f=get()"
#guard ok (frozen (unpack ++ ";if n!=42{spin()}")) (packed arrow "peek")
#guard calls (packed arrow "peek") (frozen unpack) == some [true]
def counted := providers ++ "pick::proc(count:[]int)->(int," ++ arrow ++
  "){count[0]+=1;return 42,peek}\n"
def once := "c:=[0];" ++ receiver ++ ";n:=0;n,f=pick(c[:]);if n!=42 || c[0]!=1{spin()}"
#guard ok (frozen once) counted
#guard calls counted (frozen once) == some [true]
#guard loss (packed arrow "put") unpack == some ("put","a")
#guard loss (packed weakArrow "put") unpack == some ("get()","get")
#guard loss (packed weakArrow "peek") unpack == some ("get()","get")
#guard loss (packed weakArrow "put") (receiver ++ ";_,f=get()") == some ("get()","get")
def pass := providers ++ "take::proc(x:" ++ arrow ++ ")->" ++ arrow ++ "{return x}\n"
#guard ok (frozen "f:=take(peek)") pass
#guard loss pass "f:=take(put)" == some ("put","a")
-- Other shape changes are not evidence of losing slice permission.
#guard openCase providers "g:=peek;f:fn(#ro a:[]int)->int=g"
#guard openCase providers "g:=peek;f:proc(#ro a:[]int)->bool=g"


end Production.Standard.General.Source.Raw.Tests.PortCases

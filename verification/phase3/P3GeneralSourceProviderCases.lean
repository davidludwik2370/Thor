import P3GeneralSourceStoredCases

namespace Production.Standard.General.Source.Raw.Tests.ProviderCases
open PartC RequestTests Request ProbeRunCases StoredCases
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 36000

def checked (body : String) :=
  both ++ alloc ++ "@(no_alloc) use::proc(flag:bool)->int{" ++ body ++ "}\n"
def accepts (body : String) (arg := "false") (cmd := "build") :=
  ok ("if use(" ++ arg ++ ")!=42{spin()}") (checked body) cmd
def charged (body : String) :=
  (Jobs.error (input (checked body) "n:=use(false)")).any (·.rule == "attr-no-alloc")

-- Rebinding one cell does not affect its copies. Parallel stores
-- inspect the old environment. Blanks consume a value, not a slot.
#guard accepts "f:=other;f=inc;return f(41)"
#guard charged "f:=inc;f=other;return f(41)"
#guard accepts "f:=inc;g:=f;f=other;return g(41)"
#guard charged "f:=other;g:=f;f=inc;return g(41)"
#guard accepts "f,g:=inc,other;f,g=g,f;return g(41)"
#guard charged "f,g:=inc,other;f,g=g,f;return f(41)"
#guard accepts "_,g:=other,inc;return g(41)"
#guard charged "_,g:=inc,other;return g(41)"
#guard accepts "f:=inc;{f:=other;_=f};return f(41)"
#guard accepts "f:=inc;_=f(41);f=other;return 42"
#guard charged "f:=other;_=f(41);f=inc;return 42"

-- Join the paths reaching a particular call, not each assignment
-- that happens to be written in one of the two arms.
def same := "f:=other;if flag{f=inc}else{f=inc};return f(41)"
def early := "f:=inc;if flag{f=other;return 42};return f(41)"
#guard accepts same
#guard accepts same "true" "run"
#guard accepts same "false" "vet"
#guard accepts early
#guard accepts early "true"
#guard charged "f:=inc;if flag{f=other}else{f=other};return f(41)"
#guard charged "f:=inc;if flag{f=other;return f(41)};return f(41)"
#guard accepts "f:=flag?inc:inc;return f(41)"
#guard charged "f:=flag?other:other;return f(41)"

-- A condition-dependent provider or a writing loop cannot borrow
-- the old identity. A delayed read happens at block exit.
def undecided (body : String) := openCase (checked body) "n:=use(false)"
#guard undecided "f:=inc;if flag{f=other};return f(41)"
#guard undecided "f:=flag?inc:other;return f(41)"
#guard undecided "f:=inc;for flag{f=other};return f(41)"
#guard charged "f:=inc;defer f(41);f=other;return 42"
#guard accepts "f:=other;defer f(41);f=inc;return 42"
#guard charged "f:=inc;{defer f=other;f=inc};return f(41)"
#guard accepts "f:=other;{defer f=inc;f=other};return f(41)"
#guard charged "f:=inc;defer f(41);defer f=other;return 42"
#guard accepts "f:=inc;defer f=other;defer f(41);return 42"
#guard undecided "f:=inc;defer f(41);if flag{return 42};f=other;return 42"
#guard accepts "f:=inc;defer f(41);if flag{return 42};return 42"
#guard charged "f:=other;defer f(41);if flag{return 42};return 42"
#guard accepts "f:=inc;if flag{f=other;return 42};defer f(41);return 42"
#guard accepts "f:=inc;for flag{_=f(41)};return f(41)"
#guard accepts "f:=inc;defer f(41);return 42"
#guard charged "f:=other;defer f(41);return 42"

-- A locked slice is a separate contract. A mutable callback does not
-- inherit it even if the allocation pass knows the callback's value.
def frozen (what : String) := loan.replace "f:=peek" what
def denied (what : String) :=
  (Jobs.error (input (reader ++ writer) (frozen what))).any (·.rule == "binding-slice")
#guard ok (frozen "f:>peek") (reader ++ writer) "run"
#guard ok (frozen "f:>peek") (reader ++ writer) "vet"
#guard denied "f:>put"
#guard denied "f:=put;f=peek"
#guard denied "f:=peek;f=put"
#guard denied "f:proc(a:[]int)->int=peek"
#guard ok (frozen "f:=peek;f=put" |>.replace "f(v)!=42" "f(a[:])!=1") (reader ++ writer)

#guard ok (frozen "g:=peek;f:>g") (reader ++ writer)
#guard ok (frozen "g:>peek;f:>g") (reader ++ writer)
#guard denied "g:>peek;f:=g"
#guard denied "g:=put;f:>g"
#guard accepts "f:=inc;{defer f=other;defer f=inc};f=inc;return f(41)"
#guard charged "f:=inc;{defer f=other;defer f=inc};return f(41)"
#guard accepts "f:=inc;{defer f=inc;defer f=other};return f(41)"
#guard accepts "f:=other;{defer f=inc};return f(41)"
#guard charged "f:=inc;{defer f=other};return f(41)"
#guard charged "f:=other;defer f(41);return 42;f=inc"

-- Source order in the allocation path is declaration, then call
-- sites. The originating operation remains in the selected body.
def witness (cmd : String) := do
  let src := checked "f:=inc;g:=other;f=g;return f(41)"
  let e ← Jobs.error (input src "n:=use(false)" cmd)
  let text := "package main\n" ++ ProbeCases.ti ++ Jobs.helpers ++ src
  return (e.rule,(e.location :: e.related).map fun (p : Site) =>
    String.fromUTF8? (text.toUTF8.extract p.2.1 p.2.2))
def expectedPath := some ("attr-no-alloc",[some "make([]int,2)",some "@(no_alloc)",some "f(41)"])
#guard witness "build" == expectedPath
#guard witness "run" == expectedPath
#guard witness "vet" == expectedPath


end Production.Standard.General.Source.Raw.Tests.ProviderCases

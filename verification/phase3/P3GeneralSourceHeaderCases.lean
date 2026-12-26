import P3GeneralSourceExaminedCases

namespace Production.Standard.General.Source.Raw.Tests.HeaderCases
open PartC RequestTests Request ProbeRunCases StoredCases PortCases
open ExaminedCases (ask forbidden)
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

-- The incoming prefix ends before the *whole* current field. Argument
-- order at the call site never changes the order in the declaration.
def earlier := ask "inc(seed)"
def head := inc ++ "f::proc(seed:int,v:" ++ earlier ++ ")->int{return v}"
def forward := "if f(41,42)!=42{spin()}"
#guard succeeds head forward
#guard succeeds ("f::proc(seed:int,v:" ++ earlier ++ ")->int{return v}\n" ++ inc) forward
#guard succeeds ("seed::false\n" ++ head) forward "build"
#guard badAt ("seed::1\n" ++ head.replace "seed:int" "seed:bool") "" "seed" "program-odin" "vet"
#guard succeeds head "if f(v=42,seed=41)!=42{spin()}" "run"
#guard succeeds ("seed::false\n" ++ head) forward "vet"
#guard succeeds head forward "run"
#guard succeeds (head.replace ")))->int" "))=42)->int") "if f(41)!=42{spin()}"
#guard badAt ("seed::1\n" ++ head.replace "seed:int" "seed:bool") "" "seed"
#guard badAt (head.replace "seed:int" "seed:bool") "" "seed"
#guard openCase (head.replace "seed:int,v:" "seed,v:") ""
#guard openCase (inc ++ "f::proc(v:" ++ earlier ++ ",seed:int)->int{return v}") ""
#guard succeeds ("seed::1\n" ++ inc ++ "f::proc(v:" ++ earlier ++
  ",seed:bool)->int{return v}") "if f(42,true)!=42{spin()}"
#guard openCase "seed::1\nf::proc(seed:int,v:=seed)->int{return v}" "x:=f(1)"
#guard succeeds (inc ++ "f::proc(seed:int,v:int)->" ++ ask "inc(v+seed)" ++ "{return v}") forward
#guard succeeds (inc ++ "f::proc(seed:int,v:int)->(n:" ++ earlier ++ "){return v}") forward
#guard succeeds (inc ++ "f::proc(seed:int)->(n:int,m:" ++ ask "inc(n)" ++
  "){return seed,seed}") "n,m:=f(42);if n!=42 || m!=42{spin()}"
#guard succeeds (inc ++ "f::proc(seed:int)->int{R::" ++ earlier ++
  ";v:R=seed;return v}") "if f(42)!=42{spin()}"
#guard succeeds (inc ++ "f::proc()->(seed:int){R::" ++ earlier ++
  ";v:R=42;return v}") "if f()!=42{spin()}"

-- The same formation rule underneath an alias, an inline callback
-- and a callback passed by value. A nested signature can see outer
-- constants but must supply its own value parameters.
def binary := inc ++ "add::proc(x,y:int)->int{return x+y}\n"
def arrow2 := "proc(seed:int,v:" ++ earlier ++ ")->int"
def invoke := "=add;if cb(seed=40,v=2)!=42{spin()}"
#guard succeeds (binary ++ "F::" ++ arrow2) ("cb:F" ++ invoke)
#guard succeeds binary ("cb:" ++ arrow2 ++ invoke)
#guard succeeds binary ("F::" ++ arrow2 ++ ";cb:F" ++ invoke)
def nest (binding annotation : String) := inc ++ "f::proc(seed:" ++ binding ++
  ",cb:proc(" ++ annotation ++ ")->" ++ earlier ++ ")->" ++ binding ++ "{return seed}"
#guard succeeds (nest "int" "seed:int") "if f(42,inc)!=42{spin()}"
#guard badAt ((nest "int" "seed:bool").replace "return seed" "return 0") "" "seed"
#guard openCase (nest "int" "other:int") ""
#guard succeeds ("seed::1\n" ++ nest "bool" "other:int") "if !f(true,inc){spin()}"
#guard openCase (inc ++ "f::proc(seed:int)->int{F::proc(other:int)->" ++ earlier ++ ";return seed}") ""
def cb := inc ++ "f::proc(cb:proc(x:int)->int,v:" ++ ask "cb(x=0)" ++ ")->int{return v}"
#guard succeeds cb "if f(inc,42)!=42{spin()}"
#guard succeeds (inc ++ "f::proc(cb:proc(x:int)->int,v:int)->" ++ ask "cb(x=v)" ++
  "{return v}") "if f(inc,42)!=42{spin()}"
#guard badAt (cb.replace "cb(x=0)" "cb(x=false)") "" "false"

-- A hoisted alias can see a formal or an enclosing block. The
-- declaration list's runtime bindings enter too late. A use-site
-- shadow must neither change the answer nor produce a false error.
def aliasCode := "R::" ++ earlier ++ ";v:R=42;if v!=42{spin()}"
def shadow := "seed:=false;" ++ aliasCode ++ ";_=seed"
#guard openCase inc ("seed:=1;" ++ aliasCode)
#guard openCase inc ("seed:>1;" ++ aliasCode)
#guard succeeds inc ("seed:=1;{" ++ aliasCode ++ "}")
#guard succeeds ("seed::1\n" ++ inc) shadow
#guard badAt ("seed::1\n" ++ inc) ("seed:=false;{" ++ aliasCode ++ "}") "seed"
#guard badAt ("seed::false\n" ++ inc) ("seed:=1;" ++ aliasCode) "seed"
#guard succeeds ("seed::false\n" ++ inc) ("v:R=42;R::" ++ earlier ++ ";seed::1;_=v")
#guard succeeds (inc ++ "f::proc(seed:int){" ++ shadow ++ "}") "f(1)"
#guard succeeds (inc ++ "f::proc(seed:int){{" ++ shadow ++ "}}") "f(1)"
#guard badAt (inc ++ "f::proc(seed:bool){{seed:=1;" ++ aliasCode ++ "}}") "" "seed"
#guard badAt (inc ++ "f::proc(seed:int){{seed::false;" ++ aliasCode ++ "}}") "" "seed"
#guard badAt (inc ++ "f::proc(seed:int){{seed:=false;v:" ++ earlier ++ "=42}}") "" "seed"
#guard succeeds inc ("cb:proc(x:int)->int=nil;{R::" ++ ask "cb(x=1)" ++ ";v:R=42;_=v}")

-- Choose the overload before deriving result names and order.
def picks := ProbeCases.pair ++ "flag::proc(x:bool)->(ok:bool,n:int){return x,42}\n" ++
  "pick::proc{pair,flag}\n"
#guard ProbeCases.result picks "pick(42)" == some ProbeCases.named
#guard ProbeCases.result picks "pick(true)" ==
  some (.aggregate "struct" [("ok",.native "bool"),("n",.native "int")])
#guard ProbeCases.result picks "pick(missing)" == none
def choose := picks ++ "f::proc(seed:int)->int{R::" ++ ask "pick(seed)" ++ ";return seed}"
#guard succeeds choose "if f(42)!=42{spin()}"
def computed := inc ++ "get::proc()->proc(x:int)->int{spin();return inc}\n" ++
  "f::proc(n:int)->" ++ ask "get()(x=n)" ++ "{return n}"
#guard succeeds computed "if f(42)!=42{spin()}" "run"
#guard (edges computed "f").map Prod.fst == some 0
-- The query determines an interface without running get. Even an
-- alias outside an activation does not need a live runtime context.
#guard succeeds (inc ++ "get::proc()->proc(x:int)->int{return inc}\nR::" ++
  ask "get()(x=1)") "v:R=42;if v!=42{spin()}"
#guard succeeds (inc ++ "get::proc()->proc(x:int)->int{return inc}\n")
  ("R::" ++ ask "get()(x=1)" ++ ";v:R=42;if v!=42{spin()}")
#guard badAt (computed.replace "x=n" "missing=n") "" (ask "get()(missing=n)") "call-query"
#guard badAt (computed.replace "x=n" "x=false") "" "false"

-- The alias owns its static obligations, even before first use. The
-- element read would fail if either procedure actually ran.
def src := useReader ++ "empty::proc()->[]int{a:[]int;return a}\n"
def consult (who : String) := ask ("use(read=" ++ who ++ ",a=empty())")
def global := src ++ "R::" ++ consult "peek"
def localR := "v:R=42;R::" ++ consult "peek" ++ ";if v!=42{spin()}"
def resultR := "v:R=42;if v!=42{spin()}"
#guard succeeds global resultR
#guard succeeds global resultR "run"
#guard succeeds global resultR "vet"
#guard loss (src ++ "R::" ++ consult "put") "" == some ("put","a")
#guard loss (src ++ "R::" ++ consult "put") resultR "run" == some ("put","a")
#guard loss (src ++ "R::" ++ consult "put") resultR "vet" == some ("put","a")
#guard succeeds src localR
#guard loss src (localR.replace "peek" "put") == some ("put","a")
#guard loss src ("R::" ++ consult "put") == some ("put","a")
#guard succeeds src ("g:>peek;{" ++ localR.replace "peek" "g" ++ "}")
#guard loss src ("g:=peek;{" ++ localR.replace "peek" "g" ++ "}") == some ("g","g")
#guard loss src ("g:>put;{" ++ localR.replace "peek" "g" ++ "}") == some ("g","a")
#guard succeeds src ("when false{R::" ++ consult "put" ++ "}")
#guard forbidden (global.replace "use::" "@(unused) use::") ""
#guard forbidden (src.replace "use::" "@(unused) use::") localR
#guard forbidden ("@(unused) " ++ global) ""
def inspect (who : String) := src ++ "f::proc(a:[]int)->" ++ ask ("use(a," ++ who ++ ")") ++ "{return 42}"
def use := "a:=[0];if f(a[:])!=42{spin()}"
#guard succeeds (inspect "peek") use
#guard loss (inspect "put") use == some ("put","a")
#guard loss (inspect "put") "" == some ("put","a")
#guard forbidden ((inspect "peek").replace "use::" "@(unused) use::") use
#guard succeeds (src ++ "f::proc(v:" ++ consult "peek" ++ ")->int{return v}") "if f(42)!=42{spin()}"
#guard loss (src ++ "f::proc(v:" ++ consult "put" ++ ")->int{return v}") "" == some ("put","a")
def viaSlot (ty : String) := src ++ "f::proc(a:[]int,read:" ++ ty ++ ")->" ++
  ask "use(a,read)" ++ "{return 42}"
def supply := "a:=[10];if f(a[:],peek)!=42{spin()}"
#guard succeeds (viaSlot arrow) supply
#guard loss (viaSlot weakArrow) supply == some ("read","read")
#guard loss (viaSlot weakArrow) "" == some ("read","read")
#guard loss (viaSlot arrow) (supply.replace "peek" "put") == some ("put","a")
def product (ty who : String) := src ++ "get::proc()->" ++ ty ++ "{return " ++ who ++ "}\nR::" ++
  ask "use(empty(),get())"
#guard succeeds (product arrow "peek") resultR
#guard loss (product weakArrow "peek") resultR == some ("get()","get")
#guard loss (product weakArrow "put") resultR == some ("get()","get")
#guard loss (product arrow "put") resultR == some ("put","a")

-- An inline callback type gets the same ordered checking as a named one.
def nested (who : String) := "cb:proc(a:[]int,v:" ++ ask ("use(a," ++ who ++ ")") ++
  ")->int=nil;_=cb"
#guard succeeds src (nested "peek")
#guard loss src (nested "put") == some ("put","a")
#guard loss src ("cb:proc(put:" ++ weakArrow ++ ",x:" ++ consult "put" ++
  ")->int=nil;_=cb") == some ("put","put")
#guard loss src ("F::proc(put:" ++ weakArrow ++ ",x:" ++ consult "put" ++ ")->int") ==
  some ("put","put")
-- A stored procedure with a callable input still needs a recursive
-- storage ABI. The valid case makes no admission claim for it.
#guard openCase src ("cb:proc(put:" ++ arrow ++ ",x:" ++ consult "put" ++ ")->int=nil;_=cb")
#guard badAt inc ("cb:proc(seed:bool,v:" ++ earlier ++ ")->int=nil;_=cb") "seed"
#guard badAt inc ("cb:proc(seed:bool)->" ++ earlier ++ "=nil;_=cb") "seed"
#guard badAt inc ("F::proc(seed:bool)->" ++ earlier ++ ";cb:F=nil;_=cb") "seed"
#guard loss (src ++ "F::proc(x:" ++ consult "put" ++ ")->int") "" == some ("put","a")
#guard loss (src ++ "f::proc(cb:proc(x:" ++ consult "put" ++ ")->int){}") "" ==
  some ("put","a")
#guard loss (src ++ "Q::ti.result_type_of\nf::use\nR::Q(f(empty(),put))") "" ==
  some ("put","a")
#guard loss src "Q::ti.result_type_of;f::use;R::Q(f(empty(),put))" == some ("put","a")
#guard succeeds (src ++ "when false {R::" ++ consult "put" ++ "}") ""
#guard succeeds (src ++ "R::" ++ consult "put" ++ " when false else int") resultR
#guard loss (src ++ "R::" ++ consult "put" ++ " when true else int") resultR ==
  some ("put","a")
#guard succeeds (src ++ "R::" ++ consult "peek" ++ " when true else " ++ consult "put") resultR
#guard loss (src ++ "R::" ++ consult "peek" ++ " when false else " ++ consult "put") resultR ==
  some ("put","a")


end Production.Standard.General.Source.Raw.Tests.HeaderCases

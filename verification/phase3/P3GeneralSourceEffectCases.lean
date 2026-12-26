import P3GeneralSourceJobCases

namespace Production.Standard.General.Source.Raw.Tests.EffectCases
open PartC RequestTests Process Packages.Tests Request
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def file (s : String) (cmd := "build") (tags := "#+vet no_alloc\n")
    (library := "") (flags : List String := []) : Input :=
  ⟨"/p",cmd :: flags,[],[],disk (tags ++ "package main\n" ++ s ++ "\n") library ""⟩

def atText (before t : String) (path := "/p/main.thor") : Site :=
  (path,before.utf8ByteSize,(before ++ t).utf8ByteSize)
def cause (x : Input) (loc policy : Site) (via : List Site := []) :=
  Jobs.error x == some ⟨"check","attr-no-alloc",loc,policy :: via⟩
def direct := "main::proc(){a~:=make([]int,1)}"
def tag := atText "" "#+vet no_alloc"
def refuses (cmd : String) (flags : List String := []) :=
  cause (file direct cmd (flags := flags))
    (atText "#+vet no_alloc\npackage main\nmain::proc(){a~:=" "make([]int,1)") tag

#guard refuses "build"
#guard refuses "run"
#guard refuses "vet"
#guard refuses "build" ["-disable-assert"]
#guard Jobs.out (files direct) == Jobs.expected []
#guard Jobs.out (file "main::proc(){}") == Jobs.expected []
#guard Jobs.out (file "main::proc(){a:=[1,2];_=a[:]}") == Jobs.expected []
#guard Jobs.out (file "main::proc(){when false {a~:=make([]int,1)}}") == Jobs.expected []
#guard Jobs.out (file direct "run" "// #+vet no_alloc\n") == Jobs.expected []
#guard Jobs.out (file "main::proc(){a~:=make([]int,1);_=a;}" "vet" "#+vet semicolon\n") ==
  Jobs.expected []
#guard cause (file direct "run" "#+vet no_alloc\n#+vet no_alloc\n")
  (atText "#+vet no_alloc\n#+vet no_alloc\npackage main\nmain::proc(){a~:=" "make([]int,1)") tag
#guard cause (file direct "vet" "#+vet semicolon,no_alloc\n")
  (atText "#+vet semicolon,no_alloc\npackage main\nmain::proc(){a~:=" "make([]int,1)")
  (atText "" "#+vet semicolon,no_alloc")
#guard cause (file ("@(no_alloc) " ++ direct))
  (atText "#+vet no_alloc\npackage main\n@(no_alloc) main::proc(){a~:=" "make([]int,1)")
  (atText "#+vet no_alloc\npackage main\n" "@(no_alloc)")
#guard cause (file "C::int\nunused::proc(){a~:=make([]int,1)}\nmain::proc(){}")
  (atText "#+vet no_alloc\npackage main\nC::int\nunused::proc(){a~:=" "make([]int,1)") tag

-- A file promise reaches another package only via the selected call.
def useLib := "import m \"calc\"\nmain::proc(){m.go()}"
def lib := "package calc\ngo::proc(){f()}\nf::proc(){a~:=make([]int,1)}\n"
def siteIn (before t : String) := atText before t "/p/calc/math.thor"
#guard cause (file useLib "run" (library := lib))
  (siteIn "package calc\ngo::proc(){f()}\nf::proc(){a~:=" "make([]int,1)") tag
  [atText "#+vet no_alloc\npackage main\nimport m \"calc\"\nmain::proc(){" "m.go()",
   siteIn "package calc\ngo::proc(){" "f()"]
#guard Jobs.out (file useLib "run" (library := lib.replace "go::proc(){f()}" "go::proc(){}")) ==
  Jobs.expected []
#guard cause (file useLib "vet" "" ("#+vet no_alloc\n" ++ lib))
  (siteIn "#+vet no_alloc\npackage calc\ngo::proc(){f()}\nf::proc(){a~:=" "make([]int,1)")
  (siteIn "" "#+vet no_alloc") [siteIn "#+vet no_alloc\npackage calc\ngo::proc(){" "f()"]

-- Only effects that reach the runtime policy contribute a charge.
def job := "g::proc()->int{a~:=make([]int,1);return 42}\n"
def task := "@(no_alloc) main::proc(){x:=#run g();_=x}"
#guard Jobs.out (files (job ++ task)) == Jobs.expected [42]
#guard cause (files (job ++ task.replace "#run " ""))
  (atText "package main\ng::proc()->int{a~:=" "make([]int,1)")
  (atText ("package main\n" ++ job) "@(no_alloc)")
  [atText ("package main\n" ++ job ++ "@(no_alloc) main::proc(){x:=") "g()"]
#guard cause (file (job ++ task))
  (atText "#+vet no_alloc\npackage main\ng::proc()->int{a~:=" "make([]int,1)") tag

-- A recursive component alone cannot witness an allocation.
def cycle := "a::proc(){b()}\nb::proc(){a()}\n"
def endBody := "@(no_alloc) main::proc(){if false {a()}}"
#guard Jobs.out (files (cycle ++ endBody)) == Jobs.expected []
def charged := cycle.replace "b::proc(){a()}" "b::proc(){a();s~:=make([]int,1)}"
#guard cause (files (charged ++ endBody))
  (atText "package main\na::proc(){b()}\nb::proc(){a();s~:=" "make([]int,1)")
  (atText ("package main\n" ++ charged) "@(no_alloc)")
  [atText ("package main\n" ++ charged ++ "@(no_alloc) main::proc(){if false {") "a()",
   atText "package main\na::proc(){" "b()"]

-- A back edge cannot lengthen a direct explanation when another
-- declaration adds a round to the analysis.
def selfBody := "@(no_alloc) f::proc(){if false{f()};x~:=make([]int,1)}\nmain::proc(){}"
def selfCheck (more : String) :=
  cause (files (selfBody ++ more))
    (atText "package main\n@(no_alloc) f::proc(){if false{f()};x~:=" "make([]int,1)")
    (atText "package main\n" "@(no_alloc)")
#guard selfCheck ""
#guard selfCheck "\nunrelated::proc(){}\nother::proc(){unrelated()}"
#guard cause (file direct "build" "#+vet no_alloc, semicolon\r\n")
  (atText "#+vet no_alloc, semicolon\r\npackage main\nmain::proc(){a~:=" "make([]int,1)")
  (atText "" "#+vet no_alloc, semicolon\r")


-- The same helper can occur at host and runtime sites in the same
-- expression. Its first call alone cannot explain the violation.
def twoCalls := "@(no_alloc) main::proc(){x:=(#run g()) + g();_=x}"
#guard cause (files (job ++ twoCalls) "vet")
  (atText "package main\ng::proc()->int{a~:=" "make([]int,1)")
  (atText ("package main\n" ++ job) "@(no_alloc)")
  [atText ("package main\n" ++ job ++ "@(no_alloc) main::proc(){x:=(#run g()) + ") "g()"]

def cleanUp := "work::proc(){s~:=make([]int,1)}\n"
#guard cause (files (cleanUp ++ "@(no_alloc) main::proc(){/* λ */ defer work()}"))
  (atText "package main\nwork::proc(){s~:=" "make([]int,1)")
  (atText ("package main\n" ++ cleanUp) "@(no_alloc)")
  [atText ("package main\n" ++ cleanUp ++ "@(no_alloc) main::proc(){/* λ */ defer ") "work()"]
#guard Jobs.out (file "main::proc(){a:=[1];b:=[0];copy(b[:],a[:])}") == Jobs.expected []

-- An opaque effect alone cannot manufacture a source location.
def uncatalogued : PartC.Callee := (tag,[])
#guard (Check.chargePaths [(uncatalogued,[⟨tag,.unresolved⟩])]).isEmpty
#guard (Check.chargePaths [(uncatalogued,[⟨tag,.target uncatalogued⟩])]).isEmpty
#guard (Check.chargePaths [(uncatalogued,[⟨tag,.target (atText "" "missing",[])⟩])]).isEmpty


-- Allocator entry points are conservative charges even when they release.
def restricted (decl : String) (cmd := "build") :=
  files ("@(no_alloc) " ++ decl ++ "\nmain::proc(){}") cmd
def rejected (decl : String) (cmd := "build") :=
  (Jobs.error (restricted decl cmd)).any (·.rule == "attr-no-alloc")
def accepted (decl : String) := Jobs.out (restricted decl) == Jobs.expected []
#guard (Check.chargePaths [(uncatalogued,[⟨tag,.mayAllocate⟩])]).map (·.origin) == [tag]
#guard cause (restricted "drop::proc(v:[]int){delete(v)}")
  (atText "package main\n@(no_alloc) drop::proc(v:[]int){" "delete(v)")
  (atText "package main\n" "@(no_alloc)")
#guard rejected "drop::proc(v:string){delete(v)}" "run"
#guard rejected "drop::proc(v:[dynamic]int){delete(v)}" "vet"
def release := "free::proc(v:[]int){delete(v)}\n"
#guard cause (files (release ++ "@(no_alloc) f::proc(x:[]int){free(x)}\nmain::proc(){}"))
  (atText "package main\nfree::proc(v:[]int){" "delete(v)")
  (atText ("package main\n" ++ release) "@(no_alloc)")
  [atText ("package main\n" ++ release ++ "@(no_alloc) f::proc(x:[]int){") "free(x)"]

-- A runtime header copy is distinct from result promotion and a
-- by-value number, including on unused ports and discarded results.
#guard rejected "f::proc(x:Integer){}"
#guard rejected "f::proc()->Integer{return 1}"
#guard rejected "f::proc(){x:Integer}"
#guard rejected "f::proc(){_ = Rational(1)}"
#guard rejected "f::proc(){r~:=[i*i for i in 1..<4]}"
#guard rejected "f::fn(x:string)->string{x}"
#guard rejected "f::fn()->string{\"ok\"}"
#guard accepted "f::proc(x:string)->string{return x}"
#guard accepted "f::proc(x:[]int)->[]int{return x}"
#guard accepted "f::proc(x:[2]int)->[2]int{return x}"
#guard Jobs.out (files "P::struct{x:int}\nQ::struct{p:P}\n@(no_alloc) f::fn(p:Q)->Q{p}\nmain::proc(){}") ==
  Jobs.expected []
#guard Check.storageAt (fun _ => none) true (.fixed 2 (.native "string")) == some true
#guard Check.storageAt (fun _ => none) false (.fixed 2 (.native "string")) == some false
#guard Check.storageAt (fun _ => none) false (.fixed 2 (.native "Integer")) == some true
#guard Check.storageAt (fun _ => none) false (.declared uncatalogued) == none

-- A forced expression charges every materialized destination and
-- excludes the helper's own compile-time work.
#guard Jobs.out (restricted "f::proc(){v:=#run g()}\ng::proc()->int{n~:=Integer(1);return 42}") ==
  Jobs.expected [42]
#guard (Jobs.out (restricted "f::proc(){v:=#run g()}\ng::proc()->[2]int{v~:=make([]int,3);return [1,2]}")).map
  List.length == some 1
#guard rejected "f::proc(){v:=#run g()}\ng::proc()->string{return \"ok\"}"
#guard rejected "f::proc(){x,y:=#run g()}\ng::proc()->(int,string){return 1,\"ok\"}"


-- Calling a promised template with int does not narrow its declaration.
-- Only an unannotated helper is checked at the selected specialization.
def claim (signature use : String) (cmd := "build") :=
  files ("@(no_alloc) f::proc(" ++ signature ++ "\nmain::proc(){" ++ use ++ "}") cmd
def disallow (signature use : String) (cmd := "build") :=
  (Jobs.error (claim signature use cmd)).any (·.rule == "attr-no-alloc")
def permit (signature use : String) := Jobs.out (claim signature use) == Jobs.expected []
#guard cause (claim "x:$T)->T{return x}" "_=f(1)")
  (atText "package main\n@(no_alloc) f::proc(" "x") (atText "package main\n" "@(no_alloc)")
#guard disallow "x:$T){}" ""
#guard disallow "$T:typeid,x:T)->T{return x}" "_=f(int,2)" "vet"
#guard disallow "$T:typeid)->[1]T{return [1]}" "_=f(int)"
#guard disallow "xs:[]$T)->T{return xs[0]}" "a:=[1,2];_=f(a[:])"
#guard Jobs.out (files "f::proc(x:$T)->T{return x}\n@(no_alloc) main::proc(){_=f(1)}") ==
  Jobs.expected []
#guard permit "xs:[]$T)->int{return len(xs)}" "a:=[1,2];_=f(a[:])"
#guard permit "$T:typeid){x:[]T}" "f(int)"
#guard disallow "$T:typeid){x:T}" "f(int)" "run"
#guard disallow "$T:typeid){x:T=1}" "f(int)"
#guard disallow "$T:typeid){x:[2]T}" "f(int)"
#guard disallow "$T:typeid){if false {x:T}}" "f(int)"
#guard permit "$T:typeid){when false {x:T}}" "f(int)"
#guard permit "$T:typeid){{T::int;x:T}}" "f(int)"
#guard disallow "xs:[]$T){x:=xs[0]}" "a:=[1,2];f(a[:])"
#guard disallow "xs:[]$T){ys:=xs[:];x:=ys[0]}" "a:=[1,2];f(a[:])"
#guard permit "xs:[]$T){ys:=xs[:];x:=len(ys)}" "a:=[1,2];f(a[:])"


end Production.Standard.General.Source.Raw.Tests.EffectCases

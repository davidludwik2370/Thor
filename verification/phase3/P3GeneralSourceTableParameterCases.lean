import P3GeneralSourceIndexedQueryCases

namespace Production.Standard.General.Source.Raw.Tests.TableParameterCases
open PartC RequestTests ProbeRunCases
open ExaminedCases (ask)
open DependentRequestCases (mainCalls query observed)
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 40000000

def tab (expr : String) (ty := "[1]H") :=
  IndexedQueryCases.scalar ++ "use::proc(tab:" ++ ty ++ ")->" ++ ask expr ++ "{return 42}\n"
def signatureAt (src : String) : Option (List Ground) := do
  let (s,_) ← DependentRequestCases.loaded (input src "")
  let a := Question.answers (← Question.solve s)
  let ref ← resolve s a ⟨("/p/main.thor",0,0),"use",none,[]⟩
  let h ← Types.signature s a ref.site
  return h.outputs.map (·.type)

def entered (src : String) : Bool := (do
  let (s,cmd) ← DependentRequestCases.loaded (input src "")
  let a := Question.answers (← Question.solve s)
  let ref ← resolve s a ⟨("/p/main.thor",0,0),"use",none,[]⟩
  let _ ← Body.routine s a (Requests.project cmd) ref.site
  return true).getD false
def inBody (expr : String) (ty := "[1]H") :=
  IndexedQueryCases.scalar ++ "use::proc(tab:" ++ ty ++ ")->int{x:" ++ ask expr ++ "=42;return x}\n"
def genericTab (expr : String) (ty := "[]H") :=
  IndexedQueryCases.scalar ++ "choose::proc(w:$T,tab:" ++ ty ++ ")->" ++ ask expr ++ "{return 42}\n"
def extra (ty : String) :=
  IndexedQueryCases.scalar ++ "choose::proc(data:" ++ ty ++ ",x:" ++ ask "data[0](q=1)" ++ ")->int{return x}\n"

-- Form the header from raw files even when the runtime backing for a
-- by-value array of callbacks is outside the executable fragment.
def typed (expr : String) (ty := "[1]H") :=
  signatureAt (tab expr ty) == some [.native "int"]
#guard typed "tab[0](q=2)"
#guard typed "tab[0](1)"
#guard typed "(tab[0])(q=1)"
#guard typed "tab[0](q=1)" "[]H"
#guard typed "tab[0](q=1)" "[dynamic]H"
#guard typed "tab[0](q=1)" "[1]proc(q:int)->int"
#guard typed "tab[1](q=1)" "[2]H"
#guard typed "tab[index()](index())" "[2]H"
#guard !typed "tab[1](1)"
#guard !typed "tab[false](1)"
#guard !typed "tab[0](false)"
#guard !typed "tab[0](p=1)"
#guard !typed "tab(1)"
#guard !typed "tab[0]()"
#guard !typed "tab[0](1,2)"
#guard !typed "tab[0](q=1)" "[]proc(k:int)->int"
#guard !typed "tab[0](q=1)" "[]int"
#guard typed "tab[0](k=1)" "[]proc(k:int)->int"
#guard !typed "tab[0](1)" "[]proc(q:bool)->int"
#guard !typed "tab[0](1)" "[]proc(q:int)->bool"
#guard typed "plus(1)" "[]int"
#guard typed "tab[0](1)" "[]proc(q:int)->int"
#guard !typed "tab[0]" "[]H"

-- Header, body, later parameters and abstract template signatures use
-- the same earlier slots. No callback need execute to read the result.
#guard succeeds (tab "tab[0](q=2)" "[]H") ""
#guard succeeds (tab "tab[0](q=2)" "[dynamic]H") ""
#guard succeeds (tab "tab[0](q=2)" "[]proc(q:int)->int") ""
#guard succeeds (extra "[]H") ""
#guard succeeds (extra "[dynamic]H") ""
#guard succeeds (genericTab "tab[0](q=2)") ""
#guard succeeds (genericTab "tab[0](q=2)" "[1]H") ""
#guard succeeds (genericTab "tab[0](q=2)" "[dynamic]H") ""
#guard succeeds (inBody "tab[0](q=2)" "[]H") "" "build"
#guard succeeds (inBody "tab[0](q=2)" "[]H") "" "run"
#guard succeeds (inBody "tab[0](q=2)" "[]H") "" "vet"
#guard succeeds (inBody "tab[index()](index())" "[dynamic]H") ""
#guard succeeds (inBody "tab[0](q=2)" "[]proc(q:int)->int") ""
#guard succeeds (inBody "plus(1)" "[]int") ""
#guard !entered (inBody "tab(1)" "[]H")
#guard !entered (inBody "tab[0](p=1)" "[]H")
#guard !entered (inBody "tab[0](true)" "[]H")
#guard badAt (inBody "tab[0](true)" "[]H") "" "true"
#guard badAt (tab "tab[0](false)" "[]H") "" "false"
#guard badAt (tab "tab[0](p=1)" "[]H") "" (ask "tab[0](p=1)") "call-query"
#guard badAt (inBody "tab[0](p=1)" "[]H") "" (ask "tab[0](p=1)") "call-query" "vet"
#guard badAt (tab "tab[3](1)") "" "3"

def via (ty := "[]H") := "r:" ++ ask ("use(" ++ ty ++ "{bad})") ++ "=42"
#guard succeeds (tab "tab[0](1)" "[]H") (via "[]H")
#guard succeeds (tab "tab[0](1)" "[dynamic]H") (via "[dynamic]H")
#guard mainCalls (input (tab "tab[0](1)" "[]H") (via "[]H")) == some 0
#guard succeeds (tab "tab[0](1)" "[]H") (via "[]H") "vet"
#guard !(succeeds (genericTab "tab[0](wrong=1)") "")
#guard !(succeeds (genericTab "tab[0](false)") "")

#guard badAt (inBody "tab(1)" "[]H") "" (ask "tab(1)") "call-query"
#guard badAt (tab "tab(1)" "[dynamic]H") "" (ask "tab(1)") "call-query"
#guard badAt IndexedQueryCases.scalar "v:ti.result_type_of([1]H{bad}(1))=42"
  (ask "[1]H{bad}(1)") "call-query"
#guard openCase (inBody "missing(1)" "[]H") ""

end Production.Standard.General.Source.Raw.Tests.TableParameterCases

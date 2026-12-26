import ThorElabClient

/- Core 8.7. Compare independent packets, including wrong translations
   that would remain indistinguishable to a shape-only checker. -/
namespace ElabTests
open ThorFrontInfer (Ty)
open ThorElabSpecialize
open ThorElabLayout (ABI Size Format)
open ThorElabRank (Template Choice pick candidate unique)
open ThorElabGeneric (Param resultType query fill)
open ThorInvokePilot (num)
open ThorCompositionPilot (word)
open ThorExpressions (Value)
set_option maxHeartbeats 40000000
set_option maxRecDepth 60000
set_option synthInstance.maxSize 1024

def abi : ABI := ⟨{},16⟩
def octet := Ty.atom "u8"
def byteAlias := Ty.atom "byte"
def u16 := Ty.atom "u16"
def i64 := Ty.atom "i64"
def flag := Ty.atom "bool"
def box (x : Ty) := Ty.record "a.Box" (.arg "T" x .endArgs)
def node := Ty.record "a.Node" .endArgs
def numTag (n : Int) := ThorFrontConstant.encode (.number n)
def key (n : Nat) : ThorTyped.Key := ⟨7,n,3⟩
def symbolSite : ThorLocalTyping.Site := (⟨7,3⟩,1)
def fnScope : ThorLocalTyping.Scope := ⟨⟨7,3⟩,[("go",symbolSite,.function [] [])],[]⟩
def hiddenScope := { fnScope with here := [("go",(⟨7,3⟩,15),.values [word])] }

example : ThorElabTypes.typeName {fnScope with here := [("X",symbolSite,.typeOf node)]} "X" =
    some node := by decide +kernel
example : ThorElabTypes.typeName {hiddenScope with outer := [("go",symbolSite,.typeOf node)]} "go" =
    none := by decide +kernel
example : ThorElabTypes.instantiate [("T",octet),("T",word)] (.wrap "[4]" (.use "T")) =
    some (.wrap "[4]" octet) := by decide +kernel
example : ThorElabTypes.instantiate [] (.prior "x") = none := by decide +kernel
example : ThorElabTypes.instantiate [("K",word)] (.mapOf (.use "K") (.use "V")) =
    none := by decide +kernel
example : ThorElabTypes.canonical [("T",byteAlias)] (box (.use "T")) =
    some (box octet) := by decide +kernel
example : ThorElabTypes.canonical [] (.nominal "a.M" word) ≠
    ThorElabTypes.canonical [] (.nominal "b.M" word) := by decide +kernel

def measure (w : ThorTyped.WordSize) (a : Nat) (ty : Ty) :=
  ThorElabFields.measure ⟨{word := w},a⟩ [] ty
example : measure .w32 4 (.wrap "[2]" (.wrap "^" node)) = some ⟨8,4,10⟩ := by decide +kernel
example : measure .w64 16 (.wrap "[]" octet) = some ⟨16,8,5⟩ := by decide +kernel
example : measure .w64 16 (ThorLocalTyping.signature [word] [word]) = some ⟨8,8,3⟩ :=
  by decide +kernel
example : measure .w32 4 (.nominal "site" i64) = some ⟨8,4,1⟩ := by decide +kernel
example : measure .w64 8 (.wrap "[0]" word) = some ⟨0,8,0⟩ := by decide +kernel
example : measure .w64 16 node = none := by decide +kernel
def boxDecl : ThorElabFields.Decl :=
  ⟨box (.use "T"),[("T",octet)],{},[("pair",.wrap "[2]" (.use "T")),("tail",octet)]⟩
def nodeDecl : ThorElabFields.Decl :=
  ⟨node,[],{},[("box",.wrap "[3]" (box byteAlias)),("next",.wrap "^" node)]⟩
def table := ThorElabFields.assemble true abi []
example : table [boxDecl,nodeDecl] =
    some [(node,⟨24,8,14⟩),(box octet,⟨3,1,3⟩)] := by decide +kernel
example : table [nodeDecl,boxDecl] = none := by decide +kernel
example : table [boxDecl,boxDecl] = none := by decide +kernel
example : table [{nodeDecl with members := [("self",.wrap "[2]" node)]}] = none :=
    by decide +kernel
example : table [{nodeDecl with members := [("v",octet),("v",i64)]}] = none := by decide +kernel

def layout (m : Format) (types : List Ty) :=
  let fields := types.zipIdx.map fun (t,i) =>
    ThorElabLayout.Field.mk (toString i) t ((measure .w64 16 t).getD ⟨0,0,0⟩)
  let (sz,ps) := ThorElabLayout.push m {} [] fields
  (sz,ps.map fun (p : ThorElabLayout.Position) => (p.byte,p.cell))
example : layout {} [octet,i64,u16] ≠ (⟨11,1,3⟩,[(0,0),(1,1),(9,2)]) := by decide +kernel
example : layout {} [octet,i64,u16] ≠ (⟨24,8,3⟩,[(0,0),(8,8),(16,16)]) := by decide +kernel
def pad : ThorElabFields.Struct := ⟨{},[
  ⟨"a",octet,⟨1,1,1⟩⟩,⟨"_",.wrap "[3]" octet,⟨3,1,3⟩⟩,
  ⟨"b",i64,⟨8,8,1⟩⟩,⟨"c",u16,⟨2,2,1⟩⟩]⟩
example : ThorElabFields.select true pad node "_" = none := by decide +kernel
example : ThorElabFields.select true pad node "b" = some (.select node i64 4 1) :=
  by decide +kernel
example : ThorElabFields.select true pad node "b" ≠ some (.select node i64 8 1) :=
  by decide +kernel
example : (ThorElabFields.unpack true {pad with format := {overlap := true}} node).isNone :=
  by decide +kernel
example : (ThorElabFields.unpack true pad node).map ThorExpressionOps.signatureOf =
    some ⟨[node],[octet,.wrap "[3]" octet,i64,u16]⟩ := by decide +kernel

def param : Param := {name := "T"}
def plus : Param := {name := "U",fallback := .asType (box (.use "T"))}
def count : Param := {name := "N",valueType := some octet}
def later : Param := {name := "M",valueType := some word, fallback := .value (.binary "+" (.var "N") (.literal (.number 2)))}
example : fill true [] [("T",byteAlias)] [] [param,plus] =
    some [("U",box octet),("T",octet)] := by decide +kernel
example : fill true [] [] [] [plus,param] = none := by decide +kernel
example : fill true [("U",flag)] [] [] [plus] = some [("U",flag)] := by decide +kernel
example : fill true [] [("T",word)] [] [param,param] = none := by decide +kernel
example : fill true [("T",numTag 8)] [] [] [param] = none := by decide +kernel
example : fill true [("N",word)] [] [] [count] = none := by decide +kernel
example : fill true [("N",numTag 1)] [] [] [later,count] = none := by decide +kernel
example : fill true [("N",numTag 1)] [] [] [count,later] =
    some [("M",numTag 3),("N",numTag 1)] := by decide +kernel
def cb := ThorLocalTyping.signature [word] [flag,word]
def out := Ty.record "@results" (.arg "done" flag (.arg "v1" word .endArgs))
def callbackResult : Param := {name := "R",fallback := .outputs (.use "T") [word] ["done","_"]}
example : fill true [("T",cb)] [] [] [param,callbackResult] = some [("R",out),("T",cb)] :=
    by decide +kernel
example : query cb [flag] ["done","_"] = none := by decide +kernel
example : query cb [word] ["done","_"] = some out := by decide +kernel
example : query cb [word] ["_","done"] ≠ some out := by decide +kernel
example : resultType ["one"] [node] = some node := by decide +kernel
example : resultType [] [] = none := by decide +kernel
example : resultType ["x","x"] [word,word] = none := by decide +kernel
example : resultType ["a"] [word,word] = none := by decide +kernel

def arg (ty : Ty) (i := 0) (n : Option String := none) (spread := false) :
    ThorFrontInfer.Actual := ⟨(1,i),ty,n,spread⟩
def generic : Template := {
  origin := key 1, family := 1, formals := [⟨"x",.bind "T",.required⟩],
  results := [("r",.use "T")], parameters := [param] }
def concrete (k : Nat) (ty : Ty) : Template := {
  origin := key k, family := k, formals := [⟨"x",ty,.required⟩],results := [("r",ty)] }
def matchesFor (t : Ty) (ds : List Template) :=
  (pick true [] [arg t] ds).map fun c => (c.decl.origin.declaration,c.score)
def alt := Ty.nominal "Alt" word
def fixed := concrete 2 word
def overloads := [generic,concrete 3 alt,fixed]
example : matchesFor alt overloads = [(3,5)] := by decide +kernel
example : matchesFor word overloads = [(2,5)] := by decide +kernel
example : matchesFor flag overloads = [(1,1)] := by decide +kernel
example : matchesFor word overloads.reverse = [(2,5)] := by decide +kernel
example : matchesFor (.atom "int" true) overloads = [(3,2),(2,2)] := by decide +kernel
example : unique (pick true [] [arg word] [fixed,concrete 4 word]) = none := by decide +kernel
example : matchesFor word [{fixed with enabled := false},{generic with family := 2}] =
    [(1,1)] := by decide +kernel
example : matchesFor word [{fixed with enabled := false},generic] = [] := by decide +kernel
example : candidate true [("typo",word)] [arg word] generic = none := by decide +kernel
example : candidate true [("T",word),("T",word)] [arg word] generic = none := by decide +kernel
example : candidate true [("T",octet)] [arg word] generic = none := by decide +kernel
example : candidate true [] [arg word] {generic with results := [("z",word),("z",flag)]} =
    none := by decide +kernel
def constrained : Template := {generic with
  parameters := [param,count]
  condition := some (.both (.member (.use "T") [word,octet])
    (.value (.binary ">" (.var "N") (.literal (.number 0)))))}
example : (candidate true [("N",numTag 4)] [arg byteAlias] constrained).map (·.outputs) =
    some [octet] := by decide +kernel
example : candidate true [("N",numTag 0)] [arg word] constrained = none := by decide +kernel
example : candidate true [("N",numTag 4)] [arg alt] constrained = none := by decide +kernel
def repeated := {generic with formals := [⟨"a",.bind "T",.required⟩,⟨"b",.use "T",.required⟩]}
example : candidate true [] [arg word,arg flag 1] repeated = none := by decide +kernel
example : candidate true [] [arg word 0 "a",arg word 1] repeated = none := by decide +kernel
example : candidate true [] [arg word 0 "a",arg word 1 "a"] repeated = none := by decide +kernel
example : candidate true [] [arg word 0 none true] fixed = none := by decide +kernel
def vari := {generic with formals := [⟨"xs",.bind "T",.variadic⟩]}
def spread := arg (.wrap "[]" word) 1 none true
example : candidate true [] [arg word,spread] vari = none := by decide +kernel
example : (candidate true [] [spread] vari).map (·.inputs) =
    some [.wrap "[]" word] := by decide +kernel
example : (candidate true [] [arg (.wrap "[]" word) 0 "xs"] vari).map (·.outputs) =
    some [word] := by decide +kernel
example : (candidate true [] [arg (.wrap "[]" word)] vari).map (·.outputs) =
    some [.wrap "[]" word] := by decide +kernel
example : (candidate true [] [arg word,arg word 1] vari).map (·.inputs) =
    some [.wrap "[]" word] := by decide +kernel

def c : Choice :=
  ⟨generic,[("T",word)],[⟨⟨"x",.bind "T",.required⟩,[arg word]⟩],1,[word],[word]⟩
def s := specialize {} [] c
def known := specialize {} [(0,key 2)] c
def other := {s with origin := ⟨8,1,3⟩}
def otherEnv := {s with origin := ⟨7,1,9⟩}
def data := {s with params := [("N",numTag 3)]}
def pureSpec := specialize {pureFn := true} [] c
def reg := [s,known,other,otherEnv,data,pureSpec]
def db := [(key 1,[generic])]
example : ThorElabCall.select true fnScope db "go" [] [arg word] = some c := by decide +kernel
example : ThorElabCall.select true hiddenScope db "go" [] [arg word] = none := by decide +kernel
example : address reg s = some ⟨7,1,0⟩ := by decide +kernel
example : address reg known = some ⟨7,1,1⟩ := by decide +kernel
example : address reg other = some ⟨8,1,2⟩ := by decide +kernel
example : address reg otherEnv = some ⟨7,1,3⟩ := by decide +kernel
example : address reg data = some ⟨7,1,4⟩ := by decide +kernel
example : address reg {data with params := [("N",numTag 4)]} = none := by decide +kernel
example : entry reg ⟨8,1,0⟩ = none := by decide +kernel
example : entry reg ⟨7,1,6⟩ = none := by decide +kernel
example : ThorElabCall.accept reg ⟨7,1,5⟩ {} c = false := by decide +kernel
example : ThorElabCall.accept reg ⟨7,1,1⟩ {} c = true := by decide +kernel
example : ThorElabCall.accept reg ⟨7,1,0⟩ {convention := 1} c = false := by decide +kernel
example : ThorElabCall.accept reg ⟨7,1,0⟩ {contract := 1} c = false := by decide +kernel
example : reflectAt [(key 1,⟨"Step","mangled"⟩)] reg ⟨7,1,0⟩ =
    some ("Step",[("T",word)]) := by decide +kernel
example : reflectAt [(key 1,⟨"Step","mangled"⟩)] reg ⟨7,1,0⟩ ≠
    some ("mangled",[("_T0",word)]) := by decide +kernel
example : reflectAt [(key 1,⟨"Step","mangled"⟩)] reg ⟨8,1,2⟩ = none := by decide +kernel

def p : ThorTyped.Site := ⟨1,10,18⟩
def actualCall : ThorInvokePlan.Call :=
  ⟨p,.direct ⟨7,1,0⟩,s.abi,[⟨"x",word,.required⟩],[⟨word,some "x"⟩],[]⟩
def invalidOrder : ThorInvokePlan.Call := {actualCall with
  profile := {args := [word,word],results := []}
  formals := [⟨"x",word,.required⟩,⟨"y",word,.required⟩]
  supplied := [⟨word,some "x"⟩,⟨word,none⟩]}
example : ThorInvokePlan.names invalidOrder = none := by decide +kernel
example : ThorInvokePlan.plan invalidOrder = none := by decide +kernel
example : ThorElabCall.direct reg {} [] p [] [] c = some actualCall := by decide +kernel
example : ThorElabCall.direct [] {} [] p [] [] c = none := by decide +kernel
def options := {fixed with formals := [⟨"x",word,.required⟩,⟨"y",word,.fallback (2,10)⟩]}
def bound (args ds saved) := do
  let choice ← candidate true [] args options
  let z ← ThorElabCall.call p (.indirect (ThorLocalTyping.signature [word,word] [word])) {} ds [] choice
  let vs ← ThorElabCall.arguments true (fun _ _ => none) saved choice
  ThorInvokePlan.marshal .w64 (ThorInvokePlan.plan z) vs
def defs : ThorElabCall.Defaults := [((2,10),.constant (num 6))]
def saved : ThorElabCall.Saved := [((1,2),num 2),((1,1),num 1)]
example : bound [arg word 2 "y",arg word 1 "x"] [] saved = some [num 1,num 2] := by decide +kernel
example : bound [arg word 1] defs saved = some [num 1,num 6] := by decide +kernel
example : bound [arg word 2 "y",arg word 1 "x"] defs saved ≠ some [num 2,num 1] := by decide +kernel
example : bound [arg word 1] [] saved = none := by decide +kernel
example : bound [arg word 1] defs (saved ++ saved) = none := by decide +kernel
example : ThorElabCall.grab true [((1,0),⟨byteAlias,[2]⟩)] (arg octet) =
    some ⟨octet,[2]⟩ := by decide +kernel
example : ThorElabCall.grab true [((1,0),⟨alt,[2]⟩)] (arg word) = none := by decide +kernel

example : ThorElabCall.call p (.indirect cb) {} [] [] c = none := by decide +kernel
example : ThorElabCall.call p (.indirect (ThorLocalTyping.signature [word] [word]))
    {pureFn := true} [] [] c = none := by decide +kernel
example : bound [arg word 1,arg word 1] [] saved = none := by decide +kernel

open ThorElabProgram
def lib : ThorValues.MathPow := fun x y t => x+y+t
def request : Request := {
  scope := fnScope, catalog := db, name := "go", explicit := [], actuals := [arg word],
  site := p, effects := fun _ => {}, statics := fun _ => [], defaults := fun _ => [],
  original := [], pack := fun _ _ => none, saved := [((1,0),num 42)] }
def echo := instanceOf {} [] c (fun _ => ThorInvokePilot.echo.body)
def double := {echo with spec := known, body := fun _ => .exec (.give p (.values [num 84]))}
def run (native : Bool) (ds : List Instance) (q : Request) : Option (List Value) := do
  let (prog,z,xs) ← program native abi [] [boxDecl,nodeDecl] ds q
  let w : ThorCompositionPilot.World := {state := {}}
  let h := if native then
      ThorInvokeHistory.run (ThorInvokeLink.scalar true lib) lib
        (ThorInvokeProgram.compile (fun _ => id) prog) (ThorInvokeProgram.prepare z) xs w
    else ThorInvokeHistory.observe (ThorInvokeLink.scalar false lib) lib prog z xs w
  let .ok _ vs := h 0 1 | none
  return vs
example : start true [s] request = some (actualCall,[num 42]) := by decide +kernel
example : run false [double,echo] request = some [num 42] := by decide +kernel
example : run true [double,echo] request = some [num 42] := by decide +kernel
example : run true [echo,double] request = some [num 42] := by decide +kernel
example : run true [double,echo] {request with statics := fun _ => [(0,key 2)]} =
    some [num 84] := by decide +kernel
example : run true [double] request = none := by decide +kernel
example : run true [echo,echo] request = none := by decide +kernel
example : run true [{echo with ids := []}] request = none := by decide +kernel
example : run true [echo] {request with scope := hiddenScope} = none := by decide +kernel
example : run true [echo] {request with saved := [((1,1),num 42)]} = none := by decide +kernel
example : zeros abi [(node,⟨24,8,14⟩)] [("a",0),("b",1)] [node,word] =
    some [(("a",0),⟨node,List.replicate 14 0⟩),(("b",1),num 0)] := by decide +kernel
example : zeros abi [] [("a",0)] [node] = none := by decide +kernel

def shape (e : ThorInvokeProgram.Term ThorExpressionOps.Op) :=
  let dst := ThorInvokeProgram.dst (ThorInvokeLink.scalar true lib)
    (ThorInvokeProgram.target (ThorInvokeLink.scalar true lib) lib [] 2 3) {}
  ThorExpressions.inspect dst.signatureOf
    (ThorExpressions.lower (ThorInvokeProgram.translate (fun _ => id) {}) e)
def app (t : Ty) := ThorExpressions.Source.apply
  (Sum.inl (Sum.inr actualCall) : ThorInvokeProgram.Op ThorExpressionOps.Op) (.values [⟨t,[3]⟩])
example : shape (.short false (.values [ThorExpressions.bit true]) (app word)) = none :=
    by decide +kernel
example : shape (.choose (.values [ThorExpressions.bit false]) (app word) (app flag)) = none :=
    by decide +kernel
example : shape (.choose (.values [ThorExpressions.bit true]) (app word) (.values [num 8])) =
    some [word] := by decide +kernel
example : shape (.pair (app word) (.values [ThorExpressions.bit true])) = some [word,flag] :=
    by decide +kernel

end ElabTests

import P3GeneralSourceGatherEntries
import P3GeneralSourceResults
import P3GeneralSourceLayoutCases

namespace Production.Standard.General.Source.Raw.Tests.GatherCases
open PartC Body Raw.Collection
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 12000000

def scope (src : String) : Option (Body.Context × Lexical × ThorFrontParse.Tree) := do
  let s ← exampleOf src
  let a := Question.answers (← Question.solve s)
  let p ← lookup (some s) "/p/s.thor" "sample" none a
  let d ← declared s a p
  let h ← Types.signature s a p
  let (_,body) ← d.routine
  let [binding] := children body | none
  let frame ← procedureFrame d.unit d.value
  let params := h.inputs.map (fun f => ((f.binder,h.key.2),f.param.type))
  let c : Body.Context := ⟨s,a,cmd,d.unit,h⟩
  let results := resultSlots c
  let env := {outermost s a with
    frames := [frame], types := params ++ results,writable := results.map Prod.fst,
    definitions := formals s a p params}
  return ⟨c,env,binding⟩

def inside (src : String) : Option (Body.Context × Lexical × ThorFrontParse.Tree) := do
  let ⟨c,env,b⟩ ← scope src
  let [rhs] ← group b "values" | none
  return ⟨c,env,rhs⟩

def sample (s : String) (params helpers := "") :=
  helpers ++ "\nsample::proc(" ++ params ++ "){res:=" ++ s ++ "}"

def planOf (text : String) (constant := false) (expected : Option Ground := none) :
    Option (Σ c : Body.Context, Construction c) := do
  let ⟨c,bs,t⟩ ← inside text
  return ⟨c,← operands c bs t constant expected⟩

def answer (s : String) (params helpers := "") : Option Ground := do
  let ⟨_,x⟩ ← planOf (sample s params helpers)
  return x.answer.target

#guard answer "[i*i for i in 1..<4]" == some (.slice (.native "int"))
#guard answer "[x for x in xs if x>0]" "xs:[]int" == some (.slice (.native "int"))
#guard answer "set[int]{x for x in xs}" "xs:[]int" == some (.set (.native "int"))
#guard answer "map[int]int{x=i for x,i in xs}" "xs:[]int" == some (.map (.native "int") (.native "int"))
#guard answer "[..a for a in x]" "x:[][]int" == some (.slice (.native "int"))
#guard answer "[a for a in x]" "x:set[int]" == some (.slice (.native "int"))
#guard answer "[v for k,v in x]" "x:map[int]string" == some (.slice (.native "string"))

#guard answer "[1/i for i in 0..<1 if false]" == some (.slice (.native "int"))
#guard answer "[10/i for i in 0..<3 if i>0]" == some (.slice (.native "int"))
#guard answer "[x/i for i in 0..<2]" "x:int" == some (.slice (.native "int"))


#guard answer "[v for _,v in m]" "m:map[string]int" == some (.slice (.native "int"))
#guard answer "[k for k in m]" "m:map[string]int" == some (.slice (.native "string"))
#guard answer "map[string]int{k=v+1 for k,v in m if v>0}" "m:map[string]int" ==
  some (.map (.native "string") (.native "int"))
#guard answer "map[string]int{..m for m in ms}" "ms:[]map[string]int" ==
  some (.map (.native "string") (.native "int"))
#guard answer "set[string]{..a for a in parts}" "parts:[]set[string]" == some (.set (.native "string"))
#guard answer "[..a for a in parts]" "parts:[]set[int]" == none
#guard answer "[..a for a in parts]" "parts:[]string" == none
#guard answer "map[string]int{..m for m in ms}" "ms:[]map[int]string" == none
#guard answer "set[int]{..m for m in ms}" "ms:[]map[int]int" == none
#guard answer "[v for v,i in a]" "a:set[string]" == none
#guard answer "[v for v,_ in a]" "a:set[string]" == none
#guard answer "[k for k,v in m if v]" "m:map[string]int" == none
#guard answer "[k for k in m if v]" "m:map[string]bool" == none
#guard answer "[[i for i in x] for x in xs]" "xs:[][]int" == none
#guard answer "[i for i in [k for k in a]]" "a:[]int" == none
#guard answer "[i for i in 0..<i]" == none
#guard answer "map[int]int{x for x in xs}" "xs:[]int" == none
#guard answer "set[int]{v for k,v in x}" "x:map[int]string" == none
#guard answer "[]u8{v for v in xs}" "xs:[]int" == none
#guard answer "[]u8{1 for v in xs}" "xs:[]int" == some (.slice (.native "u8"))

#guard answer "[x for x:u8 in 254..=255]" == some (.slice (.native "u8"))
#guard answer "[x for x:u8 in 254..=256]" == none
#guard answer "[i for _,i in s]" "s:string" == some (.slice (.native "int"))
#guard answer "[v for v in s]" "s:string" == some (.slice (.native "rune"))


-- The last argument is the cardinality supplied by the general
-- visit relation, not the number of trips through the loop.
def deliveredAs (s : String) (n : Nat) : Option Ground := do
  let ⟨c,bs,t⟩ ← scope ("sample::proc(){" ++ s ++ "}")
  (← Raw.Collection.binding c bs t).answer n

#guard deliveredAs "r::[x*x for x in 0..<10 if x%2==0]" 5 == some (.fixed 5 (.native "int"))
#guard deliveredAs "r::[x for x in 0..<0]" 0 == some (.fixed 0 (.native "int"))
#guard deliveredAs "r::[..[i,i] for i in 0..<3]" 6 == some (.fixed 6 (.native "int"))
#guard deliveredAs "r:[2]int:[i for i in 0..<4 if i>1]" 2 == some (.fixed 2 (.native "int"))
#guard deliveredAs "r:[2]int:[i for i in 0..<4 if i>1]" 4 == none
#guard deliveredAs "r:[1]u8:[7 for _ in 0..<1]" 1 == some (.fixed 1 (.native "u8"))
#guard deliveredAs "r:[]u8=[7 for _ in 0..<1]" 1 == some (.slice (.native "u8"))
#guard deliveredAs "r:[1]int=[7 for _ in 0..<1]" 1 == none
#guard deliveredAs "r::[]int{i for i in 0..<2}" 2 == none
#guard deliveredAs "r::set[int]{i for i in 0..<2}" 2 == none
#guard deliveredAs "r::[dynamic]int{i for i in 0..<2}" 2 == none
#guard deliveredAs "r::map[int]int{i=i for i in 0..<2}" 2 == none


def positions (expr params : String) : Option (List Nat) := do
  let ⟨_,x⟩ ← planOf (sample expr params)
  let .native d := x.input | none
  return d.positions

#guard positions "[v for _,v in x]" "x:map[int]int" == some [1]
#guard positions "[k for k,_ in x]" "x:map[int]int" == some [0]
#guard positions "[7 for _,_ in x]" "x:map[int]int" == some []
#guard positions "[k+v for k,v in x]" "x:map[int]int" == some [0,1]
#guard positions "[k for k in x]" "x:set[int]" == some [0]
#guard positions "[idx for _,idx in x]" "x:string" == some [1]
#guard positions "[k for k,k in x]" "x:map[int]int" == none
#guard positions "[v for _,v,i in x]" "x:map[int]int" == none


end Production.Standard.General.Source.Raw.Tests.GatherCases

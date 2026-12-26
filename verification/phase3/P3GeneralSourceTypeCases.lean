import P3GeneralSourceWhen
import P3GeneralSourceProgramCases

namespace Production.Standard.General.Source.Raw.Tests
open Raw.Types Sequence.Fold
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def headerOf (src : String) (file : String := "/p/s.thor")
    (project : Option Universe := none) := do
  let s ← project <|> exampleOf src
  let a := Question.answers (← Question.solve s)
  let f ← resolve s a ⟨(file,0,0),"f",none,[]⟩
  signature s a f.site

def simple := headerOf "f :: proc(a,b: int, ok:bool) -> (x,y: int, flag:bool) {}"
#guard (simple.map fun h => h.inputs.map (·.name)) == some ["a","b","ok"]
#guard (simple.map fun h => h.outputs.map (fun x => x.binder.map Prod.fst)) ==
    some [some "x",some "y",some "flag"]
#guard (simple.map fun h => (h.inputs.map (·.binder)).eraseDups.length) == some 3
#guard ((headerOf "f :: proc() -> (int,int) {}").map fun h =>
    h.outputs.map (·.binder)) == some [none,none]
#guard ((headerOf "f :: proc() -> int {}").map fun h =>
    h.outputs.map (·.binder)) == some [none]
#guard ((headerOf "f :: fn(x: int) -> int { x }").map (·.pureFn)) == some true
#guard ((headerOf "f :: proc \"c\" () {}").map (·.convention)) == some "c"

def modes := headerOf "f :: proc(#ro x: []int, y: int, #mut z: []int) {}"
#guard (modes.map fun h => h.inputs.map (·.param.permission)) ==
  some [.readOnly,.inferred,.writable]
#guard (headerOf "f :: proc(#mut x:int) {}").isNone
#guard (headerOf "f :: proc(#any_int x: int) {}").isNone
#guard (headerOf "f :: proc(x := 1) {}").any (fun h => h.inputs.map (·.param.type) == [.native "int"])
#guard (headerOf "f :: proc(x:bool = 1) {}").isNone
#guard (headerOf "f :: proc(x:int = false) {}").isNone
#guard (headerOf "f :: proc(x := missing) {}").isNone
#guard (headerOf "f :: proc(x:int) -> (x:int) {}").isNone

def one (src : String) := do
  let h ← headerOf src
  let [x] := h.inputs | none
  return x.param.type

def nested := one "Row :: struct { next: ^Row }
N :: 1 + 2
Alias :: Row
More :: Alias
f :: proc(data: map[string][][N]^More) {}"
#guard match nested with
  | some (.map (.native "string") (.slice (.fixed 3 (.pointer false (.declared k))))) =>
    k == (("/p/s.thor",13,16),[])
  | _ => false

#guard match one "f :: proc(keys: set[int]) {}" with
  | some (.set (.native "int")) => true
  | _ => false
#guard match one "f :: proc(rows: [dynamic][^]u8) {}" with
  | some (.dynamic (.pointer true (.native "u8"))) => true
  | _ => false
#guard one "f :: proc(xs: [dynamic;4][]int) {}" == some (bounded 4 (.slice (.native "int")))
#guard one "N::2\nf :: proc(xs: ^[dynamic;N+2][]int) {}" ==
  some (.pointer false (bounded 4 (.slice (.native "int"))))
#guard one "f :: proc(xs: [dynamic;0]int) {}" == some (bounded 0 (.native "int"))
#guard (one "f :: proc(xs: [dynamic;-1]int) {}").isNone
#guard (one "f :: proc(xs: [dynamic;unknown]int) {}").isNone
#guard (one "f :: proc(xs: [dynamic;true]int) {}").isNone
#guard one "f :: proc(xs: [dynamic][]int) {}" == some (.dynamic (.slice (.native "int")))
#guard match one "Each :: fn(x:int)->bool\nf :: proc(visit: Each) {}" with
  | some (.callable true "odin" [⟨.native "int",_,_,false⟩] [.native "bool"]) => true
  | _ => false
#guard match one "f :: proc(visit: proc(int,int)->(int,bool)) {}" with
  | some (.callable false "odin" [_,_] [.native "int",.native "bool"]) => true
  | _ => false

#guard (one "A :: B\nB :: A\nf :: proc(x:A) {}").isNone
#guard (one "f :: proc(xs:[-1]int) {}").isNone
#guard (one "f :: proc(xs:[unknown]int) {}").isNone
#guard (one "int :: 3\nf :: proc(x:int) {}").isNone
#guard (one "f :: proc(x:Unknown) {}").isNone
#guard (one "f :: proc(x:__thor_set_type(int)) {}").isNone

end Production.Standard.General.Source.Raw.Tests

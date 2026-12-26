import ThorParsedStorage
namespace StoreCheck
open ThorParsedFrame (frames)
open ThorParsedAllocation (valid enter invoke memory)
open ThorParsedStorage (returned)
open ThorPermitOwners
open ThorParsedHeap (view series read put Instr)
open ThorRegions (Ref)
set_option maxRecDepth 32000
set_option maxHeartbeats 26000000

def text (s : String) (arch := "arm64") : ThorFrontDiscovery.Image :=
  {disk := [⟨"input","main.thor",ThorInput.word ("package main\n" ++ s ++ "\n")⟩],
   system := "darwin", arch := arch}
def source (p t b i : String) :=
  "calc :: proc(" ++ p ++ ") -> " ++ t ++ " { " ++ b ++ " }\nmain :: proc(){ x := calc(" ++ i ++ ") }"
def example1 := source "a: bool, b: int" "(n:int,k:bool)" "return b,a" "true,2"
def example2 := source "a: $T" "T" "return a" "4"
def named := example1.replace "x :=" "x, y :="
def active (s : String) := do
  let xs ← frames true (text s) "input" [] 64 64
  xs.find? fun (e : ThorParsedFrame.Frame) => !e.2.1.isEmpty
def shape := (active named).map fun f =>
  (f.2.2.1.1,f.2.2.1.2.map fun p => (p.field.name,p.byte,p.cell))
#guard shape == some (⟨32,8,4⟩,[("a",0,0),("b",8,1),("n",16,2),("k",24,3)])
#guard shape != some (⟨18,1,4⟩,[("a",0,0),("b",1,1),("n",9,2),("k",17,3)])
#guard ((active example2).map fun f => f.2.2.1.1.bytes) == some 8
#guard ((active named).map fun f => f.2.2.2.2.map (·.field.name)) == some ["n","k"]
#guard (frames true (text example1) "input" [] 64 64).isNone
#guard (frames true (text named "unsupported") "input" [] 64 64).isNone
#guard (frames true (text named "amd64") "input" [] 64 64) == frames false (text named) "input" [] 64 64

def callFrame : Option Bool := do
  let f ← active named
  let x ← invoke false {} f [1,2,0,0]
  let y ← invoke true x f [0,4,0,0]
  return (invoke false {} f [1,2]).isNone && memory y 0 == some [1,2,0,0] &&
    memory y 1 == some [0,0] && memory y 2 == some [0,4,0,0] && memory y 3 == some [0,0]
#guard callFrame == some true

def seed : Instr := .act (.acquire 0 .bytes [0,1,2,3] (some ⟨0,3,4⟩))
def base : Ref := ⟨0,0,.bytes,0,4,true⟩
def renewRef : Ref := {base with epoch := 1}
def dropOwner : Instr := .act (.drop (.ticket base))
def rel : Instr := .act (.resize (.ticket base) [3,2,1,0])
def move : Instr := .act (.move (.ticket base) (some ⟨1,4,5⟩))
def readOp (v : Ref) : Instr := .act (.use v false)
def play (ops : List Instr) := series false {} (seed::ops)
#guard (play [dropOwner,seed]).isNone
#guard (play [.act (.drop (.borrow base))]).isNone
#guard (play [dropOwner, readOp base]).isNone
#guard (play [rel,readOp base]).isNone
#guard (play [move,dropOwner]).isNone
#guard (play [move,readOp renewRef]).isSome
#guard (play [rel,.act (.drop (.ticket renewRef))]).isSome
#guard (play [.failure,readOp base]).isNone
#guard (play [.store {base with writable := false} [7,7,7,7]]).isNone
#guard (play [.store base [7,7]]).isNone
#guard (play [readOp {base with kind := .limbs}]).isNone
#guard (play [readOp {base with size := 5}]).isNone
#guard (view {base with writable := false} 1 2 true).isNone
#guard (view base 4 0 false).isSome
#guard (view base 4 1 false).isNone
def checkReturn : Option Bool := do
  let s ← play []
  let t ← play [move]
  let out := Returned.node (.ticket base) .scalar .scalar
  let result ← returned true s out 3
  return ((returned false s out 3).map ThorStorage.roots == some (ThorStorage.roots result)) && (returned false t out 3).isNone &&
    (returned false s .scalar 3).isNone && (returned false s (.node (.borrow base) .scalar .scalar) 3).isNone
#guard checkReturn == some true

def overlap (i n j m : Nat) : Option (List Int) := do
  let a ← view base i n true
  let b ← view base j m true
  let ops := [seed,Instr.store a (List.replicate n 8),Instr.store b (List.replicate m 9)]
  let s ← series false {} ops
  guard (series true {} ops == some s)
  read s base
#guard overlap 0 3 1 3 == some [8,9,9,9]
#guard overlap 1 3 0 3 == some [9,9,9,8]

def repeatBuild : Option Bool := do
  let o : ThorParsedJobs.Settings := ⟨⟨.normal,false,[1],[1],[],[],2⟩,{},[],{limit := 2048}⟩
  let img := text "main :: proc(){x := #run []int{7,8}}"
  let (fs,[(_, .ready (.constructor v))]) ←
    ThorParsedStorage.prepare true img "input" [] 64 64 o ThorParsedHost.cold | none
  let (_,a) ← ThorParsedAllocation.material true {} v
  let (_,b) ← ThorParsedAllocation.material false a v
  let c ← step b (.drop (.ticket {base with size := 2}))
  return !fs.isEmpty && memory b 0 == some [7,8] && memory b 1 == some [7,8] &&
    (memory c 0).isNone && memory c 1 == some [7,8]
#guard repeatBuild == some true
end StoreCheck

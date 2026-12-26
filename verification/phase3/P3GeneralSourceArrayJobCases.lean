import P3GeneralSourceArrayCases

namespace Production.Standard.General.Source.Raw.Tests.ArrayJobs
open PartC RequestTests Process Request Optionals
open Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

-- Read array-shaped receipts at their declared size. The only value
-- allowed to cross this boundary is a checked, reference-free image.
def expect (s : String) := Jobs.out (Optionals.sample "" s)
def pair := "f :: proc(x:int) -> [2]int {a:=[x,x+1]; return a}"
def image (xs : List Nat) : Value := ⟨"int-array",xs.flatMap (fun v => (Jobs.value v).bits),[]⟩
#guard Jobs.out (Optionals.sample pair "a:=#run f(4);a[-1]+=3;if a[1]!=8 {spin()}") ==
  some [[image [4,5]]]
#guard Jobs.out (Optionals.sample pair "if (#run f(7))[1]!=8 {spin()}" "run") ==
  some [[image [7,8]]]
#guard Jobs.out (Optionals.sample "empty :: proc()->[0]int{return []}"
  "a:=#run empty();if len(a)!=0 {spin()}") == some [[image []]]
#guard Jobs.out (Optionals.sample "sum :: proc(a:[2]int)->int {return a[-1]+a[0]}"
  "x:=#run sum([2,5]);if x!=7 {spin()}" "vet") == Jobs.expected [7]
#guard Jobs.out (Optionals.sample "sum :: proc(a:[2]int)->int {s:=0;for x in a {s+=x};return s}"
  "x:=#run sum([2,5]);if x!=7 {spin()}") == Jobs.expected [7]
#guard expect "a:=[1,2];if (#run plus(len(a)))!=3 {spin()}" == Jobs.expected [3]
#guard expect "if 1 in [1,2] {x:=#run plus(1)} else {x:=#run plus(2)}" == Jobs.expected [2]
#guard expect "if 1 not_in [1,2] {x:=#run plus(1)} else {x:=#run plus(2)}" == Jobs.expected [3]
#guard expect "if [1,2][-1]==2 {x:=#run plus(1)} else {x:=#run plus(2)}" == Jobs.expected [2]
#guard expect "if [1,2][0]==2 {x:=#run plus(1)} else {x:=#run plus(2)}" == Jobs.expected [3]
#guard expect "if (#run plus(1)) in [1,2] {x:=#run plus(2)}" == Jobs.expected [2,3]
#guard expect "if len([twice(2),twice(3)])!=2 {spin()}" == Jobs.expected []
#guard expect "a:=[twice(1),twice(2)];if a[0]!=2 || a[1]!=4 {spin()}" == Jobs.expected [2,4]
#guard expect "a:[0]int;for x in a {y:=#run plus(2)}" == Jobs.expected []
#guard expect "a:=[1,2];for x in a {y:=#run plus(2)}" == Jobs.expected [3]

def receive (output body guardText : String) :=
  Jobs.out (Optionals.sample ("get :: proc() -> " ++ output ++ " {return " ++ body ++ "}")
    ("a:=#run get();if " ++ guardText ++ " {spin()}"))
#guard receive "[2]u8" "[1,255]" "a[0]!=1 || a[1]!=255" ==
  some [[⟨"[2]u8",[1,255],[]⟩]]
#guard receive "[2]i8" "[-1,0]" "a[0]!=-1 || a[1]!=0" ==
  some [[⟨"[2]i8",[255,0],[]⟩]]
#guard receive "[2]bool" "[true,false]" "!a[0] || a[1]" ==
  some [[⟨"[2]bool",[1,0],[]⟩]]
#guard receive "[0]bool" "[]" "len(a)!=0" == some [[⟨"[0]bool",[],[]⟩]]
#guard receive "[2][2]u8" "[[7,8],[9,10]]" "a[0][-1]!=8 || a[1][0]!=9" ==
  some [[⟨"[2][2]u8",[7,8,9,10],[]⟩]]
#guard receive "[1]f32" "[1]" "a[0]!=1" == some [[⟨"[1]f32",[0,0,128,63],[]⟩]]

def flags : Ground := .fixed 2 (.native "bool")
#guard (Compile.restoreArray flags ⟨"[2]bool",[1,0],[]⟩).isSome
#guard (Compile.restoreArray flags ⟨"[2]u8",[1,0],[]⟩).isNone
#guard (Compile.restoreArray flags ⟨"[2]bool",[2,0],[]⟩).isNone
#guard (Compile.restoreArray flags ⟨"[2]bool",[1],[]⟩).isNone
#guard (Compile.restoreArray flags ⟨"[2]bool",[1,0,1],[]⟩).isNone
#guard (Compile.restoreArray (.fixed 1 (.native "int")) (image [0,0])).isNone
#guard (Compile.restoreArray (.fixed 2 (.native "int")) (image [0])).isNone
#guard (Compile.restoreArray (.fixed 2 flags) ⟨"[4]bool",[1,0,1,0],[]⟩).isNone
#guard (Compile.serialize [(flags,.value)] [.array [.data (.flag true),.data (.flag false)]]) ==
  [⟨"[2]bool",[1,0],[]⟩]
#guard (Compile.serialize [(flags,.value)] [.array [.array [.data (.flag true),.data (.flag false)]]]).isEmpty
#guard (Compile.serialize [(.fixed 1 (.native "int"),.value)]
  [.array [.nativeWord ⟨true,64⟩ 1]]).isEmpty

end Production.Standard.General.Source.Raw.Tests.ArrayJobs

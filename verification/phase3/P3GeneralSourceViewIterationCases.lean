import P3GeneralSourceIntervalCases

namespace Production.Standard.General.Source.Raw.Tests.ViewIterationCases
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def test (s : String) (cmd := "build") := ok "" s cmd
def absentHere (s : String) := Optionals.gap "" s

-- Copy a slice header just once on loop entry. Later writes to the
-- backing array remain visible. Rebinding the header has no effect.
#guard test "a:=[1,2,3];s:=0;for v,i in a[1:] {s+=v+i};if s!=6 {spin()}"
#guard test "a:=[1,2];v:=a[:];for &x in v {x+=3};if a[0]!=4 || a[1]!=5 {spin()}" "run"
#guard test "a:=[1,2];for &x in a[1:] {x+=4};if a[0]!=1 || a[1]!=6 {spin()}" "vet"
#guard test "a:=[1,2];v:>a[:];s:=0;for x in v {s+=x};if s!=3 {spin()}"
#guard test "a:=[1,2];v:=a[:];s:=0;for x,i in v {v=a[:0];s+=x};if s!=3 || len(v)!=0 {spin()}"
#guard test "a:=[1,2];v:=a[:];s:=0;for x,i in v {a[1]=9;s+=x};if s!=10 {spin()}"
#guard test "a:=[1,2];v:=a[:];for &x in v {defer x+=2};if a[1]!=4 {spin()}"
#guard test "a:=[1,2];v:=a[:];for &x in v {x+=1;break};if a[0]!=2 || a[1]!=2 {spin()}"
#guard test "a:=[1,2];for x in a[1:1] {spin()}"
#guard test "a:[]int;for x in a {spin()}"
#guard test "a:[2]u8=[8,9];for &x,(i:u8) in a[:] {x+=i};if a[1]!=10 {spin()}"
#guard test "a:[2][2]int;for &row in a[:] {w:=row[:];w[1]=4};if a[1][1]!=4 {spin()}"
#guard test "a:[2][2]int;for row in a[:] {v:>row[:];if v[1]!=0 {spin()}}"
#guard Optionals.restricted "" "a:=[1,2];v:>a[:];for &x in v {}"
#guard Optionals.restricted "" "a:=[1,2];v:>a[:];for &x in v[1:] {x+=1}"
#guard absentHere "a:=[1,2];for x in a[:] {x=9}"
#guard absentHere "a:=[1,2];for x,(i:bool) in a[:] {}"
#guard Optionals.restricted "" "a:[2][2]int;for row in a[:] {v:=row[:]}"
def writer := "fill::proc(a:[]int){for &x in a {x+=3}}"
#guard ok writer "a:=[1,2];fill(a[:]);if a[1]!=5 {spin()}"
#guard Optionals.restricted writer "a:=[1,2];v:>a[:];fill(v)"
#guard ok "f::proc(a:[]int)->[]int{a[0]+=1;return a[1:]}"
  "a:=[1,2,3];s:=0;for x in f(a[:]) {s+=x};if s!=5 || a[0]!=2 {spin()}"
#guard ok "f::proc(a:[]int)->[]int{a[0]+=1;return a[1:]}"
  "a:=[1,2,3];if len(f(a[:]))!=2 || a[0]!=2 {spin()}"
#guard ok "f::proc(a:[]int)->[2]int{a[0]+=1;return [1,2]}"
  "a:=[1,2];if len(f(a[:]))!=2 || a[0]!=1 {spin()}"
#guard Jobs.out (Optionals.sample "total::proc()->int{a:=[2,3,4];v:=a[1:];s:=0;for x in v {s+=x};return s}"
  "if (#run total())!=7 {spin()}") == Jobs.expected [7]
#guard Jobs.out (Optionals.sample "f::proc()->int{a:=[1,2];v:=a[:];v[1]+=40;return a[1]}"
  "if (#run f())!=42 {spin()}") == Jobs.expected [42]

-- Dynamic slice lengths constrain the visited index, unlike a known
-- array domain. Early exit must not trap on a never visited index.
def narrow (flags : List String) : Option String := do
  let x := Optionals.sample "" "a:[129]int;v:=a[:];for _,(i:i8) in v {}" "run" flags
  let .executable r := (← Jobs.sample x).leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  let .trapped _ text := (← Flow.finish 18000 q).result | none
  return text
#guard test "a:[129]int;v:=a[:];for _,(i:i8) in v {break}"
#guard narrow [] == some "Typed loop index is out of range"
#guard narrow ["-disable-assert","-no-bounds-check","-o:speed"] == some "Typed loop index is out of range"

end Production.Standard.General.Source.Raw.Tests.ViewIterationCases

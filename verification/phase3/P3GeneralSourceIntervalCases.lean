import P3GeneralSourceExitCases

namespace Production.Standard.General.Source.Raw.Tests.Intervals
open PartC RequestTests Process Request Optionals
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 14000000

def body (s : String) (action := "build") := ok "" s action
def noRange (s : String) := Optionals.gap "" s

-- The iteration variable belongs to the body alone. The lower bound
-- is saved, the upper bound is read again in the next test.
#guard body "sum:=0;for i in 1..<4 {sum+=i};if sum!=6 {spin()}"
#guard body "sum:=0;for i:int in 1..=3 {sum+=i};if sum!=6 {spin()}" "run"
#guard body "sum:=0;for i:int in -1..=1 {sum+=i};if sum!=0 {spin()}" "vet"
#guard body "lo:=1;hi:=9;sum:=0;for x in lo..<hi {lo=100;hi=3;sum+=x};if sum!=3 {spin()}"
#guard body "i:=3;sum:=0;for i in 1..=i {sum+=i};if sum!=6 || i!=3 {spin()}"
#guard body "sum:=0;for _ in 0..<3 {sum+=1};if sum!=3 {spin()}"
#guard body "sum:=0;for n:=2; i in 0..<n {sum+=i};if sum!=1 {spin()}"
#guard body "top:=3;for x in 3..<top {spin()};for x in 4..=top {spin()}"
#guard noRange "for x in 3..<3 {}"
#guard noRange "for x in 4..=3 {}"
#guard noRange "for n:=2; n in 0..<n {}"
#guard body "sum:=0;for i in 1..<4 do sum+=i; if sum!=6 {spin()}"
#guard body "sum:=0;for i in (0..<3) {sum+=i};if sum!=3 {spin()}"
#guard body "x:=0;for i in 0..<2 {for j in 0..=i {x+=1}};if x!=3 {spin()}"

-- A local continue passes through reached defers. At the inclusive
-- endpoint it neither re-evaluates an upper bound changed in the body
-- nor adds one to the maximum signed value.
#guard body "sum:=0;for i in 1..=3 {defer {sum+=i};continue};if sum!=6 {spin()}"
#guard body "last:=1;sum:=0;for i in 1..=last {last=4;sum+=i;continue};if sum!=1 {spin()}"
#guard body "sum:=0;for i in 9223372036854775807..=9223372036854775807 {sum+=1;continue}
  if sum!=1 {spin()}"
#guard body "sum:=0;for i in 0..<6 {defer {sum+=1};if i==1 {break}};if sum!=2 {spin()}"
#guard ok "f::proc()->int {for i in 1..=3 {defer {if i==3 {spin()}};if i==2 {return i}};return 0}"
  "if f()!=2 {spin()}"
#guard ok single "sum:=0;for i in 0..<3 {x:=maybe(i!=1) or_continue;sum+=x}
  if sum!=84 {spin()}"

-- An annotation supplies the context for literal endpoints only.
#guard body "sum:f64=0;for i:f64 in 1..=3 {sum+=i};if sum!=6 {spin()}"
#guard body "sum:f32=0;for i:f32 in 0.5..<2.5 {sum+=i};if sum!=2 {spin()}"
#guard body "sum:f64=0;for i in 1.5..=2.5 {sum+=i};if sum!=4 {spin()}"
#guard body "x:=0;for i in plus(0)..=plus(2) {x+=i};if x!=6 {spin()}"
#guard Jobs.out (Optionals.sample "" "x:=0;for i in 1..=#run plus(2) {x+=i};if x!=6 {spin()}") ==
  Jobs.expected [3]
#guard noRange "limit:int=2;for x:f64 in 0..<limit {}"
#guard noRange "for x:bool in 1..=2 {}"
#guard noRange "for x in false..=true {}"
#guard noRange "for x in 1..<3 {x+=1}"
#guard noRange "for x in 1..<3 {};y:=x"
#guard noRange "for i,j in 0..<3 {}"
#guard noRange "for &x in 0..<3 {}"
#guard noRange "for x in 0..<unknown {}"
#guard noRange "for x:int in 1.5..<3 {}"

-- Endpoint conversion checks before iteration. The cursor and the
-- bound name preserve their signedness and full width at every use.
#guard body "x:i8=0;for i:i8 in -2..=0 {x+=i};if x != -3 {spin()}"
#guard body "x:i8=0;for i:i8 in 125..=127 {x=i;continue};if x!=127 {spin()}"
#guard body "x:u8=0;for i:u8 in 254..=255 {x=i};if x!=255 {spin()}"
#guard body "x:u16=2;for i in 0..<x {if i>1 {spin()}}"
#guard body "x:u128=0;for i:u128 in 18446744073709551615..=18446744073709551616 {x=i}
  if x!=18446744073709551616 {spin()}"
#guard body "x:i8=2;y:=-x;x*=3;x-=y;if x!=8 {spin()}"
#guard body "x:u8=255;x+=1;if x!=0 {spin()}"
#guard body "x:i8=127;x+=1;if x != -128 {spin()}"
#guard body "x:u8=1; y:=-x; if y!=255 {spin()}"
#guard body "x:u8=2;if x+x!=4 {spin()}"
#guard ok "inc::proc(n:i16)->i16{return n+1}"
  "x:=inc(300);if x!=301 {spin()}"
#guard noRange "for i:i8 in 0..<128 {}"
#guard noRange "for i:i8 in -129..=2 {}"
#guard noRange "for i:u8 in -1..<2 {}"
#guard noRange "for i:u16 in 0..<65536 {}"
#guard noRange "for i:i32 in 0..<2.5 {}"
#guard noRange "for i:u128 in 0..<340282366920938463463374607431768211456 {}"
#guard noRange "n:u8=2;for i:i8 in 0..<n {}"
#guard noRange "n:int=2;for i:u8 in 0..<n {}"
#guard noRange "n:i8=2; m:u8=1;n+=m"

#guard (Jobs.out (Optionals.sample "step::proc(x:u8)->u8{return x+1}"
  "x:=#run step(253);if x!=254 {spin()}" "vet")).any fun xs =>
  xs == [[⟨"u8",[254],[]⟩]]
#guard body "sum:=0;for i in 1..=2.5 {sum+=1};if sum!=2 {spin()}"
#guard body "sum:=0;for i in 0..<3 {i:=10;sum+=i};if sum!=30 {spin()}"
#guard body "sum:=0;for i in 0..<3 {switch i {case 1:continue};sum+=i};if sum!=2 {spin()}"

end Production.Standard.General.Source.Raw.Tests.Intervals

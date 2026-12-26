import P3GeneralSourceMemberCases
import P3GeneralSourceBufferTraceCases

namespace Production.Standard.General.Source.Raw.Tests.ExactCases
open PartC RequestTests MemberCases Resolved.Core
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 17000000

-- Context enters the untyped expression before native division and
-- rounding. Ordinary division and a prior constant keep their own type.
#guard works "r:Rational=1/3+0.25;defer delete(r);if r!=Rational(7,12){spin()}"
#guard works "r~:=Rational(1/3+0.25);if r!=Rational(7,12){spin()}"
#guard works "r~:=Rational(1/(1/2));if r!=2{spin()}"
#guard works "x~:=Rational(1,3);if x!=1/3 || 1/3!=x || x+1/3!=2/3{spin()}"
#guard works "x~:=Integer(1/3);if x!=0 || 1/3!=0{spin()}"
#guard works "z~:=Rational(D);if z!=0{spin()}" "D::1/3\n"
#guard works "if exact!=Rational(3,10){spin()}" "exact::Rational(0.1)+0.2\n"
#guard works "v~:=Rational(10,-15);if v.numerator != -2 || v.denominator!=3{spin()}"
#guard works "x:Integer=123456789012345678901234567890;defer delete(x);if x+1!=123456789012345678901234567891{spin()}"
#guard works "v~:=Integer(value=42);if v!=42{spin()}"
#guard works "v~:=Num(42);if v!=42{spin()}" "Num::Integer\n"
#guard works "if Integer(41)!=42{spin()}" "Integer::proc(n:int)->int{return n+1}\n"
#guard works "if r!=1/2{spin()}" "r::Rational(denominator=6,numerator=3)\n"

-- Evaluate written operands once, even with reversed labels. Field
-- selection and direct copies survive destruction of the source.
def bump := "bump::proc(a:[]int)->int{a[0]+=1;return a[0]}\n"
#guard works "a:=[1]int{};r~:=Rational(denominator=bump(a[:]),numerator=bump(a[:]));if a[0]!=2||r!=2{spin()}" bump
#guard works "n:=41;x~:=Rational(denominator=42,numerator=n);if x!=41/42{spin()}"
#guard works "x~:=Rational(2,denominator=6);if x!=1/3{spin()}"
#guard works "v:Rational;if v.numerator!=0 || v.denominator!=1{spin()};delete(v)"
#guard works "x:>Integer(42);delete(x);if x!=0{spin()};delete(x)"
#guard works "a:=Rational(2,6);n~:=a.numerator;d~:=a.denominator;delete(a);if n!=1||d!=3{spin()}"
#guard works "x~:=Integer(42);y~:=x;x=1;if y!=42{spin()}"
#guard works "x~:=Integer(42);y~:=Integer(1);x,y=y,x;if y!=42||x!=1{spin()}"
#guard works "x~:>Integer(41);if x!=41{spin()}"
#guard works "x~:=Integer(41);x+=1;if x!=42{spin()}" "" "run"
#guard works "x~:=Integer(41);x+=1;if x!=42{spin()}" "" "vet"
#guard returning "x:=Integer(n);defer delete(x);x+=1;if x==42{return 42};return 0" == words [42]
#guard works "x~:=Integer(-7);if x % 3 != -1 || x %% 3 != 2 || x/3 != -2{spin()}"
#guard works "x~:=Integer(2);x**=3;if x!=8 || x<<3!=64{spin()}"
#guard works "x~:=Integer(8);x/=2;if x!=4 || ~x != -5{spin()}"
#guard works "x~:=Rational(1,3);if x**(-1)!=3{spin()}"
#guard works "x~:=Rational(2);x*=1/3;if x!=2/3{spin()}"

-- Check the remaining store as well as the returned value.
#guard (Jobs.out (program "x:=Integer(42);if x!=42{spin()}")).isNone
#guard works "x:=Integer(42);if x!=42{spin()};delete(x)"
#guard works "x~:=next(41);if x!=42{spin()}" "next::proc(n:Integer)->(r:Integer){r=n+1;return}\n"
#guard works "x~:=next(41);if x!=42{spin()}" "next::proc(n:Integer)->(r:Integer){return n+1}\n"
#guard works "x~:=next(41);if x!=42{spin()}" "next::proc(n:Integer)->Integer{y:=n+1;defer delete(y);return y}\n"
#guard works "a~:=next(Integer(41));if a!=42{spin()}" "@private next::proc(x:$T)->T{return x+1}\n"
#guard works "a~:=Integer(3);if read(a)!=3{spin()}" "read::proc(n:Integer)->Integer{return n}\n"
def cube := "cube::fn(x:Integer)->Integer{x**3}\n"
#guard works "i~:=Integer(3);a~:=cube(i);if a!=27{spin()}" cube
#guard Jobs.out (program "x~:=#run inc(41);if x!=42{spin()}"
  "inc::proc(n:int)->Integer{return Integer(n)+1}\n" "run") == some [[Early.image (.whole 42)]]
#guard Jobs.out (program "v~:=cube(3);if v!=27{spin()}" cube) == some [[Early.image (.whole 27)]]
#guard Jobs.out (program "x~:=#run part(41);if x!=41/42{spin()}"
  "part::proc(n:int)->Rational{return Rational(n,42)}\n" "run") ==
    some [[Early.image (.fraction (Rat.divInt 41 42))]]
#guard (Constant.restore ⟨"Rational",ThorFrontResolve.spelling "2/4",[]⟩).isNone
#guard (Constant.restore ⟨"Integer",ThorFrontResolve.spelling "2/3",[]⟩).isNone

#guard Jobs.out (program "x~:=#run g(41);if x!=42{spin()}"
  "g::fn(n:Integer)->Integer{y~:=n+1;return y}\n") == some [[Early.image (.whole 42)]]
#guard Jobs.out (program "x~:=#run g(41);if x!=42{spin()}"
  "g::proc(n:Integer)->(r:Integer){r=n+1;return}\n") == some [[Early.image (.whole 42)]]
#guard works "x~:=Integer(2);y~:=Rational(x);if y!=2{spin()}"
#guard works "x~:=half(1);if x!=1/2{spin()}" "half::proc(n:Integer)->Rational{return Rational(n,2)}\n"

-- Inspect the actual releases, rather than accepting any non-success
-- as evidence for a live backing or a particular numeric trap.
def trace (code : String) := do
  let .executable r := (← Jobs.sample (program code "" "run")).leaf | none
  let q ← Flow.enter r.project.machine (Flow.initial [] [])
  BufferTraceCases.inspectWhere (fun v => (Numbers.Kind.read v.ty).isSome) 900 q

#guard trace "x:=Integer(42)" == some ([],.left 1)
#guard trace "x~:=Integer(42)" == some ([2],.clean)
#guard trace "x~:=Integer(42);y~:=x" == some ([2,2],.clean)
#guard trace "x~:=Integer(42);x=777" == some ([2,3],.clean)
#guard trace "x~:=Integer(42);y~:=Integer(777)" == some ([3,2],.clean)
#guard trace "x:=Integer(42);delete(x);delete(x)" == some ([2],.clean)
#guard trace "x~:=Rational(2,6);n~:=x.numerator" == some ([1,3],.clean)
#guard trace "n:=1;d:=0;x~:=Rational(n,d)" == some ([],.trapped "zero denominator" 0)
#guard trace "n:=0;x~:=Integer(3);y~:=x/Integer(n)" == some ([],.trapped "numeric domain" 1)

-- No silent fallback to native arithmetic or a mutable borrowed slot.
-- A missing derivation is not a promise about the diagnostic.
#guard MemberCases.unresolved "x~:=Integer(1.25)"
#guard MemberCases.unresolved "x~:=Integer(1,2)"
#guard MemberCases.unresolved "x~:=Rational(1,0)"
#guard MemberCases.unresolved "n:=42;x~:=Rational(denominator=0,numerator=n)"
#guard MemberCases.unresolved "x~:=Rational(denominator=3,denominator=2)"
#guard MemberCases.unresolved "x~:=Rational(foo=2,bar=3)"
#guard MemberCases.unresolved "x~:=Integer(2);y~:=x/0"
#guard MemberCases.unresolved "x~:=Integer(2);y~:=x**(-1)"
#guard MemberCases.unresolved "x~:=Integer(2);y~:=x<<(-1)"
#guard MemberCases.unresolved "x~:=Rational(2);y~:=x**(1/2)"
#guard MemberCases.unresolved "x~:=Rational(1,3);y~:=x & 1"
#guard MemberCases.unresolved "x~:=Rational(1,3);x.numerator=3"
#guard MemberCases.immutable "x~:>Integer(41);x+=1"
#guard MemberCases.unresolved "n:=2;x~:=Integer(2);y~:=x+n"
#guard MemberCases.unresolved "x~:=Integer(1);y~:=Rational(2);z~:=x+y"
#guard MemberCases.unresolved "delete(N)" "N::Integer(42)\n"
#guard MemberCases.unresolved "erase(1)" "erase::proc(x:Integer){delete(x)}\n"
#guard (Jobs.error (MemberCases.program "f()" "@(no_alloc) f::proc(){x~:=Integer(2)}\n")).any (·.rule == "attr-no-alloc")
#guard (Jobs.error (MemberCases.program "f()" "@(no_alloc) f::proc(){if Integer(2)==1{}}\n")).any (·.rule == "attr-no-alloc")
#guard (Jobs.error (MemberCases.program "f()" "f::proc(){g()}\n@(no_alloc) g::proc(){x:Integer}\n")).any (·.rule == "attr-no-alloc")
#guard MemberCases.unresolved "if bad()!=1{spin()}" "bad::fn()->int{x:=Integer(1);if x==1{return 1};return 0}\n"
#guard MemberCases.unresolved "x~:=next(41)" "next::proc(n:Integer)->(r:Integer){r=n+1;defer r=5;return}\n"

end Production.Standard.General.Source.Raw.Tests.ExactCases

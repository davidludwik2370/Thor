package main
import "core:fmt" / println, print
import ti "thor:intrinsics"
Num :: int
up :: proc(n:Num)->Num { return n+1 }
down :: proc(n:f64)->f64 { return n-1 }
adjust :: proc{up,down}
apply :: proc(x:$T, f:$F, $R:typeid=ti.result_type_of(f(T{}))) -> R {
    return f(x)
}
copy_x :: proc(#ro a:[]int, #mut b:[]int) { copy(b,a) }
main :: proc(){
    xs :> []int{2}
    ys := []int{0}
    copy_x(xs,ys)
    first :> apply(ys[0],up)
    print(first)
    println(adjust(Num(4)))
}

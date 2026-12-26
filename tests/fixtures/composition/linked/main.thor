package main
import "core:fmt"
import a "arith"
import ti "thor:intrinsics"
main :: proc() {
    n:=7
    folded := #run double(7)
    fmt.println(folded)
    two := apply(n,double)
    fmt.println(two)
    fmt.println(double(a.plus(n)))
}
apply :: proc(x:$T, f:$F, $R:typeid=ti.result_type_of(f(T{}))) -> R {
    return f(x)
}

package main
import "core:fmt"
import ti "thor:intrinsics"
up :: proc(n:int) -> int {return n+1}
apply :: proc(x:$T, f:$F, $R:typeid=ti.result_type_of(f(T{}))) -> R {
    return f(x)
}
main :: proc(){
    n:=4
    a:=apply(n,up)
    fmt.println(a)
}

package main
import "core:fmt"
f :: proc(a:$U, $T:typeid, b:T) -> (T,U) { return b,a }
main :: proc() {
    p,q:=f(false,int,12)
    fmt.println(p,q)
}

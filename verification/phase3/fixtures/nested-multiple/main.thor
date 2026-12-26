package main
import "core:fmt"
f :: proc($T:typeid,x:T) -> (T,T) { dup :: proc(y:T) -> (T,T) {return y,y}; return dup(x) }
main :: proc() {
    a,b:=f(f64,1.5)
    fmt.println(a,b)
}

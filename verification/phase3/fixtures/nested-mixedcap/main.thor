package main
import "core:fmt"
f :: proc($N:int,x:$T) -> int { g :: proc(y:T) -> int {when T == int {return N + y} else {return N - 1}}; return g(x) }
main :: proc() {
    fmt.println(f(3,4),f(8,true),f(5,6))
}

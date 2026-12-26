package main
import "core:fmt"
f :: proc($T:typeid,x:T) -> T { g :: proc(v:T) -> T {return v}; return g(x) }
main :: proc() {
    fmt.println(f(int,4),f(bool,true))
}

package main
import "core:fmt"
f :: proc($T:typeid,x:T) -> T { identity :: proc(y:T) -> T {return y}; return identity(x) }
main :: proc() {
    fmt.println(f(int,9),f(f64,1.5),f(f32,0.25))
}

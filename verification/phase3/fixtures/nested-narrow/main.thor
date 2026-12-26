package main
import "core:fmt"
f :: proc($T:typeid,x:T) -> T { identity :: proc(y:T) -> T {return y}; return identity(x) }
main :: proc() {
    fmt.println(f(i16,7),f(u8,254))
}

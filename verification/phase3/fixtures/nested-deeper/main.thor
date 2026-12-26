package main
import "core:fmt"
f :: proc($T:typeid,x:T) -> T { mid :: proc(a:T)->T {identity :: proc(y:T) -> T {return y};return identity(a)}; return mid(x) }
main :: proc() {
    fmt.println(f(f64,1.5),f(int,8))
}

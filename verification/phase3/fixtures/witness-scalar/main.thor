package main
import "core:fmt"
f :: proc($T:typeid, x:T) -> T { return x }
main :: proc() {
    fmt.println(f(i16,12),f(f64,1.5),f(string,"hello"))
}

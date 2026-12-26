package main
import "core:fmt"
outer :: proc($T:typeid) -> int { g :: proc() -> int {when T == f64 {return 1} else {return 2}}; return g() }
main :: proc() {
    fmt.println(outer(f64),outer(int))
}

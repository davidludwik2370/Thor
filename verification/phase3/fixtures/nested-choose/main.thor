package main
import "core:fmt"
f :: proc(x:$T) -> int { g :: proc() -> int {when T == int {return 1} else {return 2}}; return g() }
main :: proc() {
    fmt.println(f(1),f(true))
}

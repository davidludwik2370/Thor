package main
import "core:fmt"
import ti "thor:intrinsics"

Number :: ti.result_type_of(keep(mark(99), twice))
twice :: fn(x: $A) -> A { x+x }
keep :: fn(v: $T, f: fn(T) -> T) -> T where T in [int, bool] { f(f(v)) }
flip :: fn(x: bool) -> bool { !x }
mark :: proc(v: int) -> int {
    fmt.println(v)
    return v
}
main :: proc() {
    n: Number = 4
    fmt.println(keep(n, twice), keep(true, flip))
}

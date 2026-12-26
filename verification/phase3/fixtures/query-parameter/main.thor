package main
import "core:fmt"
import ti "thor:intrinsics"

probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
run :: proc(cb: proc(x: int) -> int) {
    Result :: ti.result_type_of(cb(probe(2)))
    v: Result = 5
    fmt.println(v)
}
main :: proc() { run(probe) }

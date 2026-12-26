package main
import "core:fmt"
import ti "thor:intrinsics"

probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
main :: proc() {
    cb := probe
    v: ti.result_type_of(cb(probe(2))) = 5
    fmt.println(v)
}

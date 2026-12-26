package main
import "core:fmt"
import ti "thor:intrinsics"

probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
choose :: proc() -> proc(x: int) -> int {
    fmt.println(92)
    return probe
}
main :: proc() {
    v: ti.result_type_of(choose()(probe(1))) = 5
    fmt.println(v)
}

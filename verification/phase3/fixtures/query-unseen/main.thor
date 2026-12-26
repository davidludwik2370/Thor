package main
import "core:fmt"
import ti "thor:intrinsics"

Selected :: ti.result_type_of(keep(probe(1)))
probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
keep :: proc(x: $T) -> T where T not_in [bool] {
    fmt.println(92)
    return x
}
main :: proc() {
    v: Selected = 9
    fmt.println(v)
}

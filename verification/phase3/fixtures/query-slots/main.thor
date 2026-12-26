package main
import "core:fmt"
import "thor:intrinsics"

Selected :: intrinsics.result_type_of(pair(probe(1)))
probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
pair :: proc(x: int) -> (int, bool) {
    fmt.println(92)
    return x, x > 0
}
main :: proc() {
    value: Selected = {6, true}
    fmt.println(value.v0, value.v1)
}

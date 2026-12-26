package main
import "core:fmt"
import ti "thor:intrinsics"

Selected :: ti.result_type_of(pair(probe(1)))
probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
pair :: proc(x: int) -> (value: int, valid: bool) {
    fmt.println(92)
    return x, x > 0
}
main :: proc() {
    value: Selected = {6, true}
    fmt.println(value.value, value.valid)
}

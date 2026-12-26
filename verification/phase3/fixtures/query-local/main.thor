package main
import "core:fmt"
import ti "thor:intrinsics"

probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
pair :: proc(x: int) -> (value: int, valid: bool) {
    fmt.println(92)
    return x, x > 0
}
main :: proc() {
    Selected :: ti.result_type_of(pair(probe(1)))
    value: Selected = {6, true}
    fmt.println(value.value, value.valid)
}

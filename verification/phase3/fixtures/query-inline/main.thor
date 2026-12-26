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
    n := 2
    value: ti.result_type_of(pair(probe(n))) = {7, false}
    fmt.println(value.value, value.valid)
}

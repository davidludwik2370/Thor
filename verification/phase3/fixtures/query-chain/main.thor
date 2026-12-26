package main
import "core:fmt"
import ti "thor:intrinsics"

Final :: ti.result_type_of(second(3))
second :: proc(x: First) -> First { return x }
First :: ti.result_type_of(first(9))
first :: proc(x: int) -> int { return x }
main :: proc() {
    v: Final = 11
    fmt.println(v)
}

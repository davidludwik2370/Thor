package main
import "core:fmt"
import _ "thor:intrinsics" / result_type_of

Selected :: result_type_of(put(probe(9)))
probe :: proc(x: int) -> int {
    fmt.println(91)
    return x
}
put :: proc(x: int, y: int = 3) -> int {
    fmt.println(92)
    return x+y
}
main :: proc() {
    v: Selected = 8
    fmt.println(v)
}

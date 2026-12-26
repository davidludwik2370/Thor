package main
import "core:fmt"
import ti "thor:intrinsics"

Selected :: ti.result_type_of(choose(mark(91), mark(92)))
Amount :: int
mark :: proc(x: Amount) -> Amount {
    fmt.println(x)
    return x
}
choose :: proc(x, y: $T) -> T {
    fmt.println(93)
    return x+y
}
main :: proc() {
    value: Selected = 7
    fmt.println(value)
    fmt.println(choose(mark(1), mark(2)))
}

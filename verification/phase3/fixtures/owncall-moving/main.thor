package main
import "core:fmt"
import "core:slice"
new_row :: proc() -> []int {
    work ~:= make([]int, 2)
    work[0], work[1] = 4, 8
    defer fmt.println(work[0])
    defer work[0] = 7
    return slice.clone(work)
}
main :: proc() {
    a ~:> new_row()
    fmt.println(a)
}

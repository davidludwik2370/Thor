package main
import "core:fmt"
new_row :: proc() -> []int { return make([]int, 3) }
main :: proc() {
    a ~:> new_row()
    fmt.println(a)
}

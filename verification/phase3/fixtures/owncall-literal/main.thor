package main
import "core:fmt"
import "core:slice"
new_row :: proc() -> []int { return slice.clone([]int{3,2,1}) }
main :: proc() {
    a ~:> new_row()
    fmt.println(a)
}

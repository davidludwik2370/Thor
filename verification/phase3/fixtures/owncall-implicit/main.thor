package main
import "core:fmt"
new_row :: fn() -> []int { make([]int, 3) }
main :: proc() {
    a ~:= new_row()
    fmt.println(a)
}

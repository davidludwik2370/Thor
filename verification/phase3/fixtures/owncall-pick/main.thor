package main
import "core:fmt"
both :: proc() -> (int, []int, []int) { return 1, make([]int, 1), make([]int, 2) }
main :: proc() {
    _,a~,b~ := both()
    a[0] = 4
    fmt.println(a,b)
}

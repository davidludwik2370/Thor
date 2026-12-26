package main
import "core:fmt"
import "core:slice"
pair :: proc() -> ([]int, int, []int) {
    return make([]int, 2), 4, slice.clone([]int{1, 2})
}
main :: proc() {
    lhs~, mid, rhs~ := pair()
    lhs[0] = mid
    rhs[1] = 9
    fmt.println(lhs, mid, rhs)
}

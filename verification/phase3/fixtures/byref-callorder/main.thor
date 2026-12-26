package main
import "core:fmt"
next :: proc(a: int) -> int { fmt.println(a); return a }
form :: proc(first: int, xs: []int, last: int) -> int { return first+xs[0]+last }
main :: proc() {
    v := form(next(1),[]int{next(2),next(3)},next(4))
    fmt.println(v)
}

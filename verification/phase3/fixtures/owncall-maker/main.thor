package main
import "core:fmt"
make_copy :: proc() -> []int { a := make([]int, 3); return a }
main :: proc() {
    xs ~:= make_copy()
    fmt.println(xs)
}

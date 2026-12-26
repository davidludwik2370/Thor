package main
import "core:fmt"
make_row :: proc() -> []int { a :> []int{7,8}; return a }
main :: proc() { xs :> make_row(); fmt.println(xs[0]) }

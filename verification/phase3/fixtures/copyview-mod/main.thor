package main
import "core:fmt"
mix :: proc(xs: []int) -> []int { xs[3] = 49; return xs[1:] }
main :: proc() {
 a := [5]int{1,2,3,4,5}
 copy(a[:],mix(a[:]))
 fmt.println(a)
}

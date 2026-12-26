package main
import "core:fmt"
show :: proc(tag: int, xs: []int) -> []int {
 fmt.println(tag)
 return xs
}
main :: proc() {
 a := [5]int{1,2,3,4,5}
 n := copy(src=show(1,a[:]),dst=show(2,a[1:]))
 fmt.println(n)
 fmt.println(a)
}

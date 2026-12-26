package main
import "core:fmt"
show :: proc(tag: int, xs: []int) -> []int {
 fmt.println(tag)
 return xs
}
main :: proc() {
 a := [5]int{1,2,3,4,5}
 n := copy(show(1,a[1:]),show(2,a[:]))
 fmt.println(n)
 fmt.println(a)
}

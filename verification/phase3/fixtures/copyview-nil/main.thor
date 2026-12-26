package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 dst: []int
 fmt.println(copy(dst,a[:]))
 fmt.println(copy(a[:],dst))
 fmt.println(dst)
}

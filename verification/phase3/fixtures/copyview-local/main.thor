package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 buf := make([]int,4)
 defer delete(buf)
 copy(buf[1:],a[:2])
 fmt.println(buf)
 fmt.println(a)
}

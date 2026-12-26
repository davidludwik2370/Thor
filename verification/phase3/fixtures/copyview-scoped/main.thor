package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 buf ~:= make([]int,4)
 copy(buf,a[:])
 fmt.println(buf)
 fmt.println(a)
}

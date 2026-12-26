package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 fmt.println(copy(src=a[:3],dst=a[1:]))
 fmt.println(a)
}

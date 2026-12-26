package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 _ = copy(a[1:],a[:4])
 fmt.println(a)
}

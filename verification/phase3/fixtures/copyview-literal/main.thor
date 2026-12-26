package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 fmt.println(copy(a[2:],[]int{9,7}))
 fmt.println(a)
}

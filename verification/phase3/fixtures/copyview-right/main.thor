package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 n := copy(a[1:],a[:])
 fmt.println(a)
 fmt.println(n)
}

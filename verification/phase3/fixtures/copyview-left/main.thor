package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 n := copy(a[:],a[1:])
 fmt.println(a)
 fmt.println(n)
}

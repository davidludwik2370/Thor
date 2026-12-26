package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 part :> a[1:3]
 copy(a[:],part)
 fmt.println(part)
 fmt.println(a)
}

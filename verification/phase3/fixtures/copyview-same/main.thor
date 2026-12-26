package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 r :> a[1:-1]
 fmt.println(copy(a[1:-1],r))
 copy(a[:],a[:])
 fmt.println(a)
}

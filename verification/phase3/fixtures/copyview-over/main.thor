package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 r :> a[:-1]
 n := copy(a[-3:],r[1:])
 fmt.println(n)
 fmt.println(r)
 fmt.println(a)
}

package main
import "core:fmt"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 b := [3]int{6,7,8}
 fmt.println(copy(a[2:4],b[:]))
 copy(b[1:],a[3:])
 fmt.println(a)
 fmt.println(b)
}

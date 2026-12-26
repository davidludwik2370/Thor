package main
import "core:fmt"
import "core:slice"
main :: proc() {
 a := [5]int{1,2,3,4,5}
 view :> a[1:]
 buf := slice.clone(view)
 defer delete(buf)
 buf[1] = 42
 fmt.println(view)
 fmt.println(buf)
}

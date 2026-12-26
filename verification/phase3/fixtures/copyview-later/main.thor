package main
import "core:fmt"
fill :: proc(dst, src: []int) {
 defer copy(dst,src)
 src[0] = 42
}
main :: proc() {
 a := [5]int{1,2,3,4,5}
 fill(a[2:],a[:2])
 fmt.println(a)
}

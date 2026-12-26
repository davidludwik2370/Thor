package main
import "core:fmt"
fill :: proc(src, dst: []int) {
 dst[1] = src[0]
}
go :: proc(src, dst: []int) { fill(dst=dst,src=src[1:]) }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 go(dst=b[:],src=lock)
 fmt.println(b)
}

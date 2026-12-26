package main
import "core:fmt"
get :: proc(src, out: []int) -> ([]int, []int, bool) {
 return src[:1], out[1:], true
}
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 _, tail := get(lock,b[:]) or_panic
 tail[0] = 33
 fmt.println(tail)
 fmt.println(b)
}

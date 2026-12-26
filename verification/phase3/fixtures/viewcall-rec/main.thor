package main
import "core:fmt"
get :: proc(xs: []int, n:int) -> int {
 if n <= 1 { return xs[0] }
 return get(xs[1:],n-1)
}
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 b[0] = get(lock,2)
 fmt.println(b)
}

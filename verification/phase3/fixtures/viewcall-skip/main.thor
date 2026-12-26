package main
import "core:fmt"
test :: proc(x: []int) -> (int, []int, bool) {
 fmt.println(18)
 return 4, x[1:], true
}
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 n := 3
 n, _, _ = test(lock)
 b[1] = n
 fmt.println(b)
}

package main
import "core:fmt"
refer :: proc(xs: []int) -> []int { return xs[:] }
store :: proc(#mut x:[]int) { x[0] = 4 }
through :: proc(x:[]int) { store(refer(x)) }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 through(b[:])
 fmt.println(b)
 fmt.println(lock)
}

package main
import "core:fmt"
set :: proc(#ro src, #mut dst: []int) { dst[0] = src[1] }
both :: proc(#mut first, second: []int) { fmt.println(len(first), len(second)) }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 set(lock,b[:])
 both(b[:],lock)
 fmt.println(b)
}

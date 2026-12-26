package main
import "core:fmt"
parts :: proc(data, dst: []int) -> ([]int, []int) { return data[1:], dst[:] }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 _, two := parts(lock,b[:])
 two[0] = 31
 fmt.println(two)
 fmt.println(b)
}

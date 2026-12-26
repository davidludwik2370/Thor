package main
import "core:fmt"
read_only :: proc(#ro data: []int) -> []int { return data[1:] }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 view :> read_only(a[:])
 b[0] = view[1]
 fmt.println(b)
 fmt.println(lock)
}

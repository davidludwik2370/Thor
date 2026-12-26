package main
import "core:fmt"
head :: proc(#ro data: []int) -> int { return data[0] }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 b[0] = head(lock)
 b[1] = head(a[1:])
 fmt.println(b)
}

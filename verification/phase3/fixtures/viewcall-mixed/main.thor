package main
import "core:fmt"
prefix :: proc(x: []int) -> []int { return x[:2] }
relay :: proc(x: []int) -> []int { return prefix(x) }
main :: proc() {
 a := [3]int{5,6,7}
 b := [2]int{1,2}
 lock :> a[:]
 r := relay(a[:])
 s :> relay(lock)
 r[1] = 25
 b[0] = s[-1]
 fmt.println(a)
 fmt.println(b)
 fmt.println(s)
}

package main
import "core:fmt"
increase :: proc(xs: []int) { for &v in xs { defer v += 1; if v == 2 { continue }; v += 2 } }
main :: proc() {
    a := [3]int{1,2,3}
    increase(a[:])
    fmt.println(a)
}

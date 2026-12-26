package main
import "core:fmt"
adjust :: proc(xs: []int) { for &v,i in xs { v += i+2 } }
main :: proc() {
    a := []int{3,5,9}
    adjust(a)
    fmt.println(a)
}

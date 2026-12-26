package main
import "core:fmt"
change :: proc(a: []int) -> [1]int { a[0] = 8; return [1]int{4} }
main :: proc() {
    a := [1]int{4}
    x := a == change(a[:])
    fmt.println(x,a)
}

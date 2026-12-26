package main
import "core:fmt"
change :: proc(a: []int) -> [2]int { a[1] = 8; return [4,5] }
main :: proc() {
    a := [4,5]
    x := [a[0],a[1]] == change(a[:])
    fmt.println(x,a)
}

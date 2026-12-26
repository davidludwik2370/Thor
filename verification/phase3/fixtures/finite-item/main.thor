package main
import "core:fmt"
change :: proc(a: []int) -> int { a[1] = 8; return 5 }
main :: proc() {
    a := [4,5]
    x := a[1] == change(a[:])
    fmt.println(x,a)
}

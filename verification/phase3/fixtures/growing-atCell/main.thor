package main
import "core:fmt"
change :: proc(xs: []int) -> int { xs[0] = 19; return 22 }
main :: proc() {
    a := []int{2, 3}
    fmt.println(a[0], a[0]+1, change(a), a[0])
}

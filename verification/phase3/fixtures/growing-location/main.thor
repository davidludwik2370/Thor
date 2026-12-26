package main
import "core:fmt"
index :: proc() -> int { fmt.println(1); return 0 }
change :: proc(xs: []int) -> int { fmt.println(2); xs[0] = 19; return 22 }
main :: proc() {
    a := [2]int{2, 3}
    fmt.println(a[index()], change(a[:]), a[0])
}

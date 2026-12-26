package main
import "core:fmt"
change :: proc(n: []int) -> int { n[0] = 33; return 7 }
main :: proc() {
    a := [2]int{1,2}
    fmt.println(a,a[0], change(a[:]), a)
}

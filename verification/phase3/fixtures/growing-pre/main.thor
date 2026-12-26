package main
import "core:fmt"
change :: proc(xs: []int) -> int { xs[0] = 19; return 22 }
main :: proc() {
    a := []int{2,3}
    i := 0
    fmt.println(a[i],change(a),a[0])
}

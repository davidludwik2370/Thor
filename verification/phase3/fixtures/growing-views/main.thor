package main
import "core:fmt"
change :: proc(xs: []int) -> int { xs[0] = 19; return 22 }
main :: proc() {
    a := []int{2,3}
    b :> a[:]
    i := 0
    fmt.println(a[0],b[0],a[-2],a[1-1],a[i],change(a),a[0])
}

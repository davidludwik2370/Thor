package main
import "core:fmt"

@(contract={.consume(xs) if ok})
dispose_if :: proc(xs: []int, drop: bool) -> (ok: bool) {
    if drop { delete(xs); return true }
    return false
}

main :: proc() {
    a := make([]int, 2)
    b := make([]int, 2)
    a[0] = 16
    b[0] = 28
    x := dispose_if(a, false)
    y := dispose_if(b, true)
    if !y { fmt.println(b[0]); delete(b) }
    if !x { fmt.println(a[0]); delete(a) }
}

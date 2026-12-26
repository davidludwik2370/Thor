package main
import "core:fmt"

@(contract={.consume(xs) if ok})
dispose_if :: proc(xs: []int, drop: bool) -> (ok: bool) {
    if drop { delete(xs); return true }
    return false
}

main :: proc() {
    a := make([]int, 2)
    b := make([]int, 3)
    x := dispose_if(a, false)
    y := dispose_if(b, true)
    if !y { delete(b) }
    if !x { delete(a) }
    fmt.println(x, y)
}

package main
import "core:fmt"

@(contract={.consume(xs) if ok})
dispose_if :: proc(xs: []int, drop: bool) -> (ok: bool) {
    if drop { delete(xs); return true }
    return false
}

main :: proc() {
    a := make([]int, 2)
    ok := dispose_if(a, false)
    if ok { return }
    defer delete(a)
    fmt.println(len(a))
}

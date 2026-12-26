package main
import "core:fmt"

@(contract={.take(xs) if !kept})
take_if :: proc(xs: []int, drop: bool) -> (kept: bool) {
    if drop { delete(xs); return false }
    return true
}

main :: proc() {
    a := make([]int, 2)
    kept := take_if(a, false)
    if kept { delete(a) }
    fmt.println(kept)
}

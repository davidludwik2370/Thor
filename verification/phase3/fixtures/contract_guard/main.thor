package main
import "core:fmt"
@(contract={.consume(xs) if ok})
drop :: proc(xs: []int, dispose: bool) -> (ok: bool) {
    if dispose { delete(xs); return true }; return false
}
main :: proc() {
    a := make([]int, 1)
    ok := drop(a, false); if !ok { delete(a) }
    fmt.println(3)
}

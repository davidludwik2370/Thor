package main
import "core:fmt"
@(contract={.consume(xs) if ok})
drop :: proc(xs: []int, dispose: bool) -> (ok: bool) {
    if dispose { delete(xs); return true }; return false
}
pass :: proc(consuming: bool, x: []int) -> bool { return drop(x, consuming) }
main :: proc() {
    a := make([]int, 1)
    ok := pass(false, a); if !ok { delete(a) }
    fmt.println(3)
}

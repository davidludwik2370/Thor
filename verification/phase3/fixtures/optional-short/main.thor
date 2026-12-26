package main
import "core:fmt"
work :: proc(x: int) -> (int, bool) { fmt.println(x); return x*2, x>1 }
go :: proc(x: int) -> bool {
    defer fmt.println(45)
    y := work(x) or_return
    fmt.println(y)
    return true
}
main :: proc() {
    fmt.println(go(1))
    fmt.println(go(2))
}

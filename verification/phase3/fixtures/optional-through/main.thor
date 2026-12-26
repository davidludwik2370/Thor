package main
import "core:fmt"
read :: proc(ok: bool) -> (int, bool) {
    fmt.println(ok)
    return 42, ok
}
check :: proc(ok: bool) -> (answer: int, valid: bool) {
    answer = 9
    valid = true
    defer fmt.println(answer)
    defer fmt.println(valid)
    value := read(ok) or_return
    fmt.println(89)
    return value, true
}
main :: proc() {
    for flag in [false, true] {
        a, b := check(flag)
        fmt.println(a)
        fmt.println(b)
    }
}

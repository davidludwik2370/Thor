package main
import "core:fmt"

mark :: proc(n: int) -> int { fmt.println(n); return n }
pair :: proc(a, b: int, ready: bool) -> (int, int, bool) {
    fmt.println(a)
    return a, b, ready
}
get :: proc(x: $T, present: bool) -> (T, bool) { return x, present }

choose :: proc(ready: bool) -> (value: int, ok: bool) {
    scratch ~:= make([]int, 1)
    value = 17
    ok = true
    scratch[0] = mark(4) + (get(2, ready) or_return) + mark(5)
    value = scratch[0]
    return
}

main :: proc() {
    a, b := pair(1, 2, true) or_else (mark(11), mark(12))
    fmt.println(a+b)
    a, b = pair(3, 4, false) or_else (mark(13), mark(14))
    fmt.println(a+b)
    _, c :> pair(5, 6, false) or_else (_, mark(15))
    fmt.println(c)
    d, e := pair(7, 8, true) or_panic
    fmt.println(d+e)
    f, ok := choose(false)
    if !ok { fmt.println(f) }
    fmt.println(choose(true) or_panic)
}

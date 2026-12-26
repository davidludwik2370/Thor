package main
import "core:fmt"

Envelope :: struct { origin: Pair, enabled: bool, count: int }

mark :: proc(i: int) -> int {
    fmt.println(i)
    return i
}

make_point :: fn(x: int) -> Alias {
    Pair{x, x + 1}
}

main :: proc() {
    p := Envelope{count = mark(9), origin = {y = mark(2), x = mark(1)}}
    fmt.println(p)
    saved := p
    p.origin.x, p.count = p.count, p.origin.x
    p.enabled = true
    fmt.println(saved)
    fmt.println(p)
    p.origin = make_point(13)
    fmt.println(p.origin.y)
    rows := [p.origin, {4, 5}]
    fmt.println(rows)
    fmt.println(Envelope{})
}

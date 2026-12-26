package main
import "core:fmt"
probe :: proc(ok: bool) -> (int, int, bool) {
    fmt.println(ok)
    return 12, 14, ok
}
mark :: proc(n: int) -> int { fmt.println(n); return n }
main :: proc() {
    a, b := probe(true) or_else (mark(1), mark(2))
    fmt.println(a)
    fmt.println(b)
    a, b = probe(false) or_else (mark(3), mark(4))
    fmt.println(a)
    fmt.println(b)
    _, c := probe(false) or_else (_, mark(5))
    fmt.println(c)
    d, _ := probe(true) or_else (mark(6), _)
    fmt.println(d)
}

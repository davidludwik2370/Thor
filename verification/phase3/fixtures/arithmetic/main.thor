package main
import "core:fmt"

Pair :: struct { a, b: int }
Same :: Pair
admit :: fn(x: $T) -> T where T in [int, Same] && T not_in [bool] { x }
power :: fn(x: int, n: int) -> int { x ** n }

mark :: proc(v: int) -> int {
    fmt.println(v)
    return v
}

main :: proc() {
    b :> admit(2)
    fmt.println(-b ** 2)
    fmt.println(mark(2) ** mark(3) ** mark(2))
    fmt.println(mark(1) in [mark(1), mark(2)] ? 11 : 12)
    fmt.println(b not_in (-2..<2) ? 13 : 14)
    fmt.println(min(**[?]int{mark(4), mark(-3)}))
    fmt.println(max(9, **[2]int{2, 8}))
    p := admit(Pair{3, 4})
    q := {mark(6), 5} + p
    fmt.println(q.a)
    fmt.println(q.b)
    fmt.println(#run power(3, 4))
}

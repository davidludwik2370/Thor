package main
import "core:fmt"

mark :: proc(i: int) -> int {
    fmt.println(i)
    return i
}

make_row :: proc() -> [2]int {
    fmt.println(99)
    return [mark(5), mark(6)]
}

main :: proc() {
    fmt.println(len(make_row()))
    fmt.println(make_row()[mark(-1)])
    a := [10, 20]
    a[mark(0)], a[mark(1)] = mark(7), mark(8)
    fmt.println(a)
    v := a[mark(0):mark(2)]
    fmt.println(v)
}

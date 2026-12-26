package main
import "core:fmt"

mark :: proc(n: int) -> int {
    fmt.println(n)
    return n
}

main :: proc() {
    row ~:= make([]int, 4)
    row[2] = 9
    view := (row)[mark(1):]
    (view)[mark(-2)] = mark(6)
    a := ((row))[mark(2)]
    b := a == 6 ? (view)[mark(1)] : (row)[mark(3)]
    fmt.println(mark((row)[mark(-2)]))
    fmt.println(b)
}

package main
import "core:fmt"

mark :: proc(i: int) -> int {
    fmt.println(i)
    return i
}

Pair :: struct { left, right: int }
Box :: struct { pair: Pair, tag: int }

main :: proc() {
    row ~:= make([]int, 3)
    row[1] = 5
    row[2] = 6
    view := row[1:]
    row[mark(-2)], view[mark(0)], row[mark(2)] = mark(row[2]), mark(7), mark(row[1])
    fmt.println(row[1])
    fmt.println(view[1])
    box := Box{Pair{1, 2}, 3}
    box.pair.left, box.pair.right, box.tag = box.tag, box.pair.left, box.pair.right
    fmt.println(box.pair.left)
    fmt.println(box.pair.right)
    fmt.println(box.tag)
    i := 0
    i, row[i] = 1, 32
    fmt.println(i)
    fmt.println(row[0])
}

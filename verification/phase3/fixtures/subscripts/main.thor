package main
import "core:fmt"

mark :: proc(i: int) -> int {
    fmt.println(i)
    return i
}

sum :: fn(xs: []int) -> int {
    i := 0
    total := 0
    for i < len(xs) {
        total = total + xs[i]
        i = i + 1
    }
    return total
}

main :: proc() {
    row ~:= make([]int, 5)
    row[0] = 9
    row[-1] = 8
    middle := row[mark(1):mark(-1)]
    middle[mark(-2)] = mark(6)
    fmt.println(len(middle))
    fmt.println(row[2])
    fmt.println(sum(row))
}

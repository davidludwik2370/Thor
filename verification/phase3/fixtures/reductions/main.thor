package main

import "core:fmt"
import * "thor:basic"

mark :: proc(n: int) -> bool {
    print(n)
    return n > 0
}

both :: fn(x, y: bool) -> bool { and(x, y) }
total :: fn(x: []int) -> int { sum(x) }

main :: proc() {
    print(and())
    fmt.println(or())
    print(and(mark(-1), mark(2)))
    print(or(mark(3), mark(-4)))
    print(#run both(true, true))
    print(#run basic.or(false, true))
    a ~:= make([]int, 2)
    a[0] = 9223372036854775807
    a[1] = 1
    print(total(a))
    print(sum(a[:0]))
}

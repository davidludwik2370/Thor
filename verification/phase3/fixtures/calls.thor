package main
import "core:fmt"

main :: proc() {
    a := make([]int, 1)
    defer delete(a)
    b := a[:]
    value :> combine(mark(2), mark(3))
    if value == 23 || mark(8) == 8 {
        fill(b, value)
    }
    if value != 23 && mark(9) == 9 {
        fmt.println(0)
    }
    fmt.println(read_back(a))
}

mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}

combine :: fn(x: int, y: int) -> int { x * 10 + y }

fill :: proc(row: []int, n: int) {
    row[0] = n + sum(3)
}

sum :: proc(n: int) -> int {
    if n == 0 { return 0 }
    return n + sum(n - 1)
}

read_back :: proc(row: []int) -> int {
    tmp := make([]int, 1)
    defer delete(tmp)
    tmp[0] = row[0]
    if tmp[0] > 0 {
        return tmp[0]
    }
    return 0
}

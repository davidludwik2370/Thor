package main
import "core:fmt"

main :: proc() {
    a := make([]int, 1)
    b := a[:]
    delete(a)
    x := first(b)
    fmt.println(x)
}

first :: proc(row: []int) -> int {
    return row[0]
}

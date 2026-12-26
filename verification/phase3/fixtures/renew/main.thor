package main
import "core:fmt"

value :: fn(n: int) -> int {
    row := make([]int, 1)
    defer delete(row)
    old := row
    row = make([]int, 1)
    delete(old)
    i := 0
    for i < n {
        row[0] = row[0] + i
        if i == 3 { return row[0] }
        i = i + 1
    }
    return row[0]
}

main :: proc() {
    fmt.println(value(0))
    fmt.println(value(3))
    fmt.println(value(8))
}

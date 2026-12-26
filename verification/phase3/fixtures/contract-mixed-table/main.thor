package main
import "core:fmt"

@(contract={.drain(rows)})
clear_rows :: proc(rows: [][]int) {
    for row in rows { delete(row) }
}

@(contract={.write(dst), .read(src)})
copy_first :: proc(dst: []int, #ro src: []int) {
    dst[0] = src[0]
}

@(contract={.read(xs)})
first :: proc(#ro xs: []int) -> int { return xs[0] }

main :: proc() {
    rows := make([][]int, 2)
    defer delete(rows)
    for i in 0..<len(rows) { rows[i] = make([]int, 1) }
    a := rows[0]
    b := rows[1]
    a[0] = 12
    b[0] = 39
    fmt.println(first(a))
    copy_first(a, b)
    fmt.println(first(a))
    clear_rows(rows)
}

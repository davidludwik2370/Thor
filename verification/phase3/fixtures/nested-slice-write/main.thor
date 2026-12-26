package main
import "core:fmt"

change :: proc(a: [][]int) { a[0] = a[1] }

main :: proc() {
    rows := [][]int{{1, 2}, {3, 4}}
    change(rows)
    fmt.println(rows[0][1])
}

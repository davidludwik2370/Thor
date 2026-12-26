package main /*odin-bounds*/
import "core:fmt"

main :: proc() {
    row ~:= make([]int, 3)
    row[2] = 42
    i := len(row) - 4
    fmt.println(fetch(row, i))
}

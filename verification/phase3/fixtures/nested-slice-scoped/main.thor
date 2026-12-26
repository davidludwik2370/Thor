package main
import "core:fmt"

main :: proc() {
    rows ~:= make([][]int, 2)
    fmt.println(len(rows))
    fmt.println(len(rows[1]))
}

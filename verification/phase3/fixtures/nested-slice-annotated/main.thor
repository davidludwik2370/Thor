package main
import "core:fmt"

main :: proc() {
    rows: [][]int = {{9}, {}, {2}}
    fmt.println(rows[0][0])
}

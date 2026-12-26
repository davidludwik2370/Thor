package main
import "core:fmt"

main :: proc() {
    rows :> [][]int{{1, 2}, {}, {2, 3}}
    fmt.println(rows[-1][-1])
}

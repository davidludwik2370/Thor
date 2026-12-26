package main
import "core:fmt"

main :: proc() {
    rows := [][]int{{1,2},{},{2,3}}
    a := [dynamic]int{..row for row in rows}
    defer delete(a)
    fmt.println(len(a))
    fmt.println(a[2])
}

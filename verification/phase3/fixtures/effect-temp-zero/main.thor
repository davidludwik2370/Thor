package main
import "core:fmt"

main :: proc() {
    defer delete(make([]int,0))
    fmt.println(0)
}

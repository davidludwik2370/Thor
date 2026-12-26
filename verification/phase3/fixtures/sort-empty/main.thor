package main
import "core:fmt"
import "thor:basic"

main :: proc() {
    x := basic.sorted([]int{})
    defer delete(x)
    fmt.println(len(x))
}

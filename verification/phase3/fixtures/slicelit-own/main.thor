package main
import "core:fmt"
fresh :: proc() -> []int {
    data := make([]int, 2)
    data[1] = 8
    return data
}
main :: proc() {
    a := fresh()
    defer delete(a)
    fmt.println(a)
}

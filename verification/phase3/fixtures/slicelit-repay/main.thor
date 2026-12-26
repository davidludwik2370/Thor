package main
import "core:fmt"
main :: proc() {
    data := make([]int, 2)
    other := data
    other[1] = 27
    fmt.println(data)
    delete(other)
}

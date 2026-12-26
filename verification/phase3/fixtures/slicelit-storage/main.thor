package main
import "core:fmt"
show :: proc() {
    values := []int{1, 2, 3}
    values[0] += 1
    fmt.println(values)
}
main :: proc() {
    show()
    show()
}

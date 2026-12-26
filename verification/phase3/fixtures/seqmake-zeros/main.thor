package main
import "core:fmt"
allocate :: proc(n: int) {
    a ~:= make([]int, n)
    fmt.println(len(a))
}
main :: proc() {
    allocate(0)
    allocate(3)
}

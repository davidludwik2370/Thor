package main
import "core:fmt"
change :: proc(xs: []int) -> int { xs[0] = 42; return 6 }
main :: proc() {
    data ~:= make([]int, 2)
    data[1] = 5
    fmt.println(data, change(data), data[:])
}

package main
import "core:fmt"
shift :: proc(v: [dynamic]int) { v[0] = 42 }
main :: proc() {
    v ~:= make([dynamic]int, 1, 3)
    shift(v)
    fmt.println(v,cap(v))
}

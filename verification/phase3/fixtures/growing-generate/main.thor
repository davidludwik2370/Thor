package main
import "core:fmt"
make_values :: proc(n: int) -> [dynamic]int {
    v := make([dynamic]int, 0, n)
    for i in 0..<n { append(&v, i+1) }
    return v
}
main :: proc() {
    v ~:= make_values(4)
    defer fmt.println(len(v))
    append(&v, 5)
    fmt.println(v)
}

package main
import "core:fmt"
mark :: proc(n: int) -> int { fmt.println(n); return n }
main :: proc() {
    data := []int{i for i in mark(-2)..=mark(1)}
    defer delete(data)
    empty ~:= [x for x in mark(4)..<mark(3)]
    fmt.println(data[0], data[-1], len(empty))
}

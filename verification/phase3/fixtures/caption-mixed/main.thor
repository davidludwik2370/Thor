package main
import "core:fmt"
Record :: struct { tag: string, ready: bool, data: []int }
main :: proc() {
    values := [3, 5, 9]
    a := Record{"item", true, values[:]}
    b := a
    a.tag = "other"
    values[0] = 4
    fmt.println(a)
    fmt.println(b)
}

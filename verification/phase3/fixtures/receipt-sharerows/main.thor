package main
import "core:fmt"
Rows :: struct { a: []int, b: []int }
rows :: proc(n: int) -> Rows { v := make([]int,n); return {v,v} }
main :: proc() {
    n := 2
    t := rows(n)
    defer delete(t.a)
    t.a[0] = 9
    fmt.println(t)
}

package main
import "core:fmt"
Rows :: struct { a: []int, b: []int }
rows :: fn(n: int) -> Rows { v := make([]int,n); v[0]=3; return {v,v} }
main :: proc() {
    n := 2
    t := rows(n)
    defer delete(t.a)
    defer delete(t.b)
    t.a[0] = 9
    fmt.println(t)
}

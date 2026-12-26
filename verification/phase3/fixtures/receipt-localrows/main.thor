package main
import "core:fmt"
Rows :: struct { a: []int, b: []int }
rows :: fn(n: int) -> Rows { v := make([]int,n); t := Rows{v,v}; return t }
main :: proc() {
    n := 2
    t := rows(n)
    defer delete(t.a)
    defer delete(t.b)
    t.a[0] = 9
    fmt.println(t)
}

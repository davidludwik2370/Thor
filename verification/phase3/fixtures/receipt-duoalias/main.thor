package main
import "core:fmt"
Pair :: struct { first: string, second: string, count: int }
pair :: fn(i: int) -> Pair { x := f"n={i}"; y := x; return {x,y,i} }
main :: proc() {
    n := 3
    p := pair(n)
    defer delete(p.first)
    defer delete(p.second)
    fmt.println(p)
}

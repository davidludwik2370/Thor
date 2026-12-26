package main
import "core:fmt"
Pair :: struct { first: string, second: string, count: int }
pair :: fn(i: int) -> Pair { x := f"one{i}"; y := f"two{i}"; return Pair{x,y,i} }
main :: proc() {
    p := pair(3)
    defer delete(p.first)
    defer delete(p.second)
    fmt.println(p)
}

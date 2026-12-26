package main
import "core:fmt"
Pair :: struct { first: string, second: string, count: int }
pair :: fn(i: int) -> Pair { return Pair{count=i, first=f"a{i}"} }
main :: proc() {
    p := pair(3)
    defer delete(p.first)
    defer delete(p.second)
    fmt.println(p)
}

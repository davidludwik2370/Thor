package main
import "core:fmt"
f :: fn($T:typeid,x:T) -> int {len(x)}
main :: proc() {
    xs := make([]int,4)
    defer delete(xs)
    fmt.println(f([]int,xs),f(string,"å"))
}

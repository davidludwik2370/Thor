package main
import "core:fmt"
Bag :: struct { nums: []int, title: string }
build :: fn(n: int) -> Bag { xs := make([]int, n); xs[0] = n; return Bag{xs,f"len {n}"} }
main :: proc() {
    b := build(2)
    defer delete(b.nums)
    defer delete(b.title)
    fmt.println(b)
}

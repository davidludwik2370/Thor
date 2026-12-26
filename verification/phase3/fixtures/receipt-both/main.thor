package main
import "core:fmt"
Bag :: struct { nums: []int, title: string }
build :: fn(n: int) -> Bag { return Bag{make([]int,n),f"len {n}"} }
main :: proc() {
    b := build(2)
    defer delete(b.nums)
    defer delete(b.title)
    fmt.println(b)
}

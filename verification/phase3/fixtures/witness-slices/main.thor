package main
import "core:fmt"
count :: proc($T:typeid, x:T) -> int { return len(x) }
main :: proc() {
    xs := make([]int,3)
    defer delete(xs)
    fmt.println(count([]int,xs))
}

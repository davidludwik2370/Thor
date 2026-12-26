package main
import "core:fmt"

item :: proc(i: int) -> int { fmt.println(i); return i }

main :: proc() {
    xs := set[int]{item(1), item(2), item(1)}
    defer delete(xs)
    n := len(xs)
    hit := 1 in xs
    miss := 9 not_in xs
    fmt.println(n, hit, miss)
}

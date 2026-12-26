package main
import "core:fmt"

main :: proc() {
    a: []int
    v, found := min(..a)
    fmt.println(v, found)
    v, found = max(-7, ..a)
    fmt.println(v, found)
    fmt.println(max(..a) or_else 12)
}

package main
import "core:fmt"
main :: proc() {
    within :: 2 in 1..<3
    fmt.println(within)
    fmt.println(2 in [1, 2, 3])
    fmt.println(4 not_in [1, 2, 3])
}

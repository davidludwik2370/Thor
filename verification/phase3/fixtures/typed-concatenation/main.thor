package main
import "core:fmt"

main :: proc() {
    b: [2]f32 > [1, 0.25]
    fmt.println(b)
    fmt.println([1, 2] ++ [3])
}

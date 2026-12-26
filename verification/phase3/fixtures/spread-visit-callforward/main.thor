package main
import "core:fmt"

main :: proc() {
    fmt.println(flat[1])
    flat :: [i for i in 0..<last]
    last :: 3
}

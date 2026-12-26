package main
import "core:fmt"

main :: proc() {
    fmt.println(len(flat))
    flat :: [i for i in 0..<limit]
    limit :: 3
}

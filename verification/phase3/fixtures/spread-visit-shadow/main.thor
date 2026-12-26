package main
import "core:fmt"

limit :: 6

main :: proc() {
    flat :: [i for i in 0..<limit]
    limit :: 3
    fmt.println(len(flat))
}

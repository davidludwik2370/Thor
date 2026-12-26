package main
import "core:fmt"

main :: proc() {
    flat :: [i for i in 1..=3]
    fmt.println(len(flat))
}

package main
import "core:fmt"

main :: proc() {
    if true { fmt.println(Pair{1, 2})
    Pair :: struct { x, y: int } }
    fmt.println(Pair{5, 6})
    Pair :: struct { y, x: int }
}

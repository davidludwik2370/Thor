package main
import "core:fmt"

main :: proc() {
    Row :: struct { tag: string, n: int }
    row := Row{"alpha", 9}
    fmt.println(row)
}

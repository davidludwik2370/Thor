package main
import "core:fmt"

main :: proc() {
    n:=8
    message, _ := switch {case true: f"number {n}",set[int]{1, 2}
    case: f"other {n}",set[int]{3}}
    defer delete(message)
    fmt.println(message)
}

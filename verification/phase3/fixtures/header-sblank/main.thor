package main
import "core:fmt"

main :: proc() {
    s,_ := f"text {7}",set[int]{1,2}
    defer delete(s)
    fmt.println(s)
}

package main
import "core:fmt"

main :: proc() {
    s,k:=f"left {2}",f"right {3}"
    defer delete(k)
    defer delete(s)
    fmt.println(s,k)
}

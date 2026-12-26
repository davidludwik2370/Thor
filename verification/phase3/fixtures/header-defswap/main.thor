package main
import "core:fmt"

main :: proc() {
    s:=f"one {1}"
    defer delete(s)
    old:=s
    s=f"two {2}"
    fmt.println(s,old)
    delete(old)
}

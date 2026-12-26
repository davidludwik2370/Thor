package main
import "core:fmt"

main :: proc() {
    s:=f"kept {3}"
    defer delete(s)
    _,n:=(s when true else f"lost {1}"),4
    fmt.println(s,n)
}

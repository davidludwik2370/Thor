package main
import "core:fmt"
Names :: struct { a, b: string }
main :: proc() {
    v := Names{"north", "south"}
    copy := v
    v.a, v.b = v.b, v.a
    fmt.println(copy)
    fmt.println(v)
    v.a = "changed"
    fmt.println(v.a, copy.a, v.b)
}

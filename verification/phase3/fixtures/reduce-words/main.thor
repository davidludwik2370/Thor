package main
import "core:fmt"

main :: proc() {
    v, ok := max(-1, ..[]i16{-128, 127})
    u := min(**[2]u8{8, 2})
    fmt.println(v, ok, u, type_of(u) == u8)
}

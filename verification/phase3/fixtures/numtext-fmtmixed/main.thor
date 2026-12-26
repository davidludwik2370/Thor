package main
import "core:fmt"
main :: proc() {
    x := u32(9)
    fmt.println(f"{x:#w}|{x:+06w}|{x:+04v}|{x:04T}|{x:.3d}")
    fmt.println(f"{12:#w}|{12:+06w}|{12:+04v}|{12:04T}|{12:.3d}")
}

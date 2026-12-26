package main
import "core:fmt"

main :: proc() {
    a := ["cat", "bear"]
    b := ["cat", "bird"]
    fmt.println(a != b, a == ["cat", "bear"])
}

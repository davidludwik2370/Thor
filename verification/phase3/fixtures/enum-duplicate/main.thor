package main
import "core:fmt"
Key :: enum {one=1, two=1}
main :: proc() {
    fmt.println(Key.two, int(Key.one))
}

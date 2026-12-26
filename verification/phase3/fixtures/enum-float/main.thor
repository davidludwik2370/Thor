package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    fmt.println(Kind(1.0))
}

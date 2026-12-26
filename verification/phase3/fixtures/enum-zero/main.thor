package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x: Kind
    fmt.println(x, int(x))
}

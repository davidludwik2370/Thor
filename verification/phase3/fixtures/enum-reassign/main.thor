package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:Kind = .special
    x = .last
    fmt.println(x)
}

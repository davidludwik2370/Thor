package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    a: Kind = true ? .special : .last
    fmt.println(a)
}

package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Other :: enum {ordinary, special, last}
K :: Kind
main :: proc() {
    a: Kind = .special
    b := Other(a)
    fmt.println(b, b == .special)
}

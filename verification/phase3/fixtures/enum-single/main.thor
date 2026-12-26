package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=Kind.last
    v := switch x {case .ordinary, .special, .last: 1}
    fmt.println(v)
}

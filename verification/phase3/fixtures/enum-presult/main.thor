package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=Kind.last
    v := #partial switch x {case .ordinary: 1
    case: 9}
    fmt.println(v)
}

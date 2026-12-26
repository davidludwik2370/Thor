package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=Kind.last
    v := switch x {case .ordinary,.special: 1
    case .last: 9
    case: 11}
    fmt.println(v)
}

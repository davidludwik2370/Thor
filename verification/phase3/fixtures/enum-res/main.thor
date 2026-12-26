package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x := Kind.last
    y := switch x {case .ordinary,.special: 4
    case .last: 7}
    fmt.println(y)
}

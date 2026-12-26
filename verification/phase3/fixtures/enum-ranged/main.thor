package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=Kind.last
    v:=switch x {case .ordinary..<.last: 3
    case .last: 7}
    fmt.println(v)
}

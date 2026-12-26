package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x := Kind.last
    t := Kind.ordinary
    switch x {case t: fmt.println(2)
    case .ordinary,.special,.last: fmt.println(1)}
}

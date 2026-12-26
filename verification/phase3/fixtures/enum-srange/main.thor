package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x := Kind.last
    switch x {case .ordinary..=.special: fmt.println(1)
    case .last: fmt.println(2)}
}

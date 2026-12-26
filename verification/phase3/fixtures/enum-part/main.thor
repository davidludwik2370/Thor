package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=Kind.last
    #partial switch x {case .ordinary: fmt.println(1)
    case:fmt.println(9)}
}

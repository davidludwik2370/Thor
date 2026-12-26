package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=Kind(5)
    switch x {case .ordinary,.special:fmt.println(1)
    case .last:fmt.println(9)}
    fmt.println("after")
}

package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
flip :: proc(k:Kind) -> Kind { if k == .ordinary { return .special }; return .last }
main :: proc() {
    a := #run flip(.ordinary)
    fmt.println(a)
}

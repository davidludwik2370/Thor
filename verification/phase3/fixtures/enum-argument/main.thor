package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
flip :: proc(k:Kind) -> Kind { if k == .ordinary {return .special}; return .ordinary }
main :: proc() {
    x := flip(.ordinary)
    fmt.println(x, flip(x))
}

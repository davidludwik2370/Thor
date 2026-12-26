package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
pick :: proc() -> Kind {return .ordinary}
main :: proc() {
    fmt.println(.ordinary == pick(), .last > pick())
}

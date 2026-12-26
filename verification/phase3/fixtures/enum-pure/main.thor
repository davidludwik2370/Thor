package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
identity :: fn(k:Kind) -> Kind { k }
main :: proc() {
    fmt.println(identity(.special))
}

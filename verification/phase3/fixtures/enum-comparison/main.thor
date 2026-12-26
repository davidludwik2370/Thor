package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    k := Kind.ordinary
    fmt.println(.special > k, k < .last, Kind.last != .ordinary)
}

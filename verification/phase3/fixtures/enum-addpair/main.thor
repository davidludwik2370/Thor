package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=Kind.ordinary
    fmt.println(x+Kind.special)
}

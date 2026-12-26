package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    fmt.println(int(Kind.last), int(Kind.ordinary))
}

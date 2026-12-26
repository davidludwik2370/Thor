package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    i:=1.9
    fmt.println(Kind(i))
}

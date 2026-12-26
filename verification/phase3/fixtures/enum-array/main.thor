package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    x:=[2]Kind{.last,.ordinary}
    fmt.println(x[0],x[1])
}

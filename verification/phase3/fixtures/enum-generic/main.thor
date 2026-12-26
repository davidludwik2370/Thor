package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
id :: proc(x:$T) -> T {return x}
main :: proc() {
    x:=id(Kind.special)
    fmt.println(x, x == .special)
}

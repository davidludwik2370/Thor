package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
run :: proc(k:Kind = .special) -> Kind {return k}
main :: proc() {
    fmt.println(run(),run(.last))
}

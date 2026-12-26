package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Mode :: distinct Kind
main :: proc() {
    x:Mode = .special
    fmt.println(x,type_of(x)==Kind)
}

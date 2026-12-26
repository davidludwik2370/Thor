package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Other :: enum {ordinary, special, last}
K :: Kind
main :: proc() {
    n := K.last
    a:Kind = .ordinary
    fmt.println(type_of(n)==Kind, type_of(a)==Other, n, a)
}

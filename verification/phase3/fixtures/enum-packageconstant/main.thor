package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
K :: Kind.special
main :: proc() {
    fmt.println(K, K==.special)
}

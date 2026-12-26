package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    K :: Kind.special
    fmt.println(K, K==.special)
}

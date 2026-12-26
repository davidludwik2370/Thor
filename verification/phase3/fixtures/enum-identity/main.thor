package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
main :: proc() {
    k : Kind = .special
    fmt.println(k, Kind.ordinary, int(Kind.last), k == .special)
}

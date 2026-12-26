package main
import "core:fmt"
Kind :: enum {foo=1,bar=1}
R :: struct {k:Kind, bad:Kind}
main :: proc() {
    r:=R{Kind.bar,Kind(7)}
    fmt.println(r)
}

package main
import "core:fmt"
D :: distinct int
ident :: fn(v:$T)->T {return v}
main :: proc() {
    fmt.println(ident(D(4)),ident(2))
}

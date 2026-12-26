package main
import "core:fmt"
Kind :: enum {ordinary, special, last}
Other :: enum {ordinary, special, last}
K :: Kind
Pair :: struct {left:K, right:Other}
main :: proc() {
    p:=Pair{.ordinary,.special}
    fmt.println(p.left,p.right,type_of(p.left)==K)
}

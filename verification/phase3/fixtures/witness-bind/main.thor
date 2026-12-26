package main
import "core:fmt"
pick :: fn($T: typeid, x: T) -> T { x }
forward :: fn(x: $A) -> A { pick(A,x) }
main :: proc() {
    fmt.println(forward(9),forward(false))
}

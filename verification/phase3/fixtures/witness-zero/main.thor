package main
import "core:fmt"
make_zero :: proc($T:typeid) -> T { x: T; return x }
main :: proc() {
    fmt.println(make_zero(int),make_zero(bool))
}

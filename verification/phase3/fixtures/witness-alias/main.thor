package main
import "core:fmt"
Number :: int
pick :: fn($T: typeid, x: T) -> T { x }
main :: proc() {
    fmt.println(pick(Number,8),pick(int,5))
}

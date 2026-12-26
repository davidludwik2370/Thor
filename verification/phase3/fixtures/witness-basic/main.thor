package main
import "core:fmt"
pick :: fn($T: typeid, x: T) -> T { x }
main :: proc() {
    fmt.println(pick(int,4),pick(bool,true))
}

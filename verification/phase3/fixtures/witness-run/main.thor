package main
import "core:fmt"
pick :: fn($T: typeid, x: T) -> T { x }
THREE :: #run pick(int,3)
main :: proc() {
    ok :: #run pick(bool,true)
    fmt.println(THREE,ok)
}

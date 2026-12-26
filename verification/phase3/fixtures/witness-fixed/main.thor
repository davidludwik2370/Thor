package main
import "core:fmt"
Pair :: struct { key: int, flag: bool }
pass :: proc($T: typeid, x: T) -> T { return x }
main :: proc() {
    fmt.println(pass(Pair,{4,true}))
}

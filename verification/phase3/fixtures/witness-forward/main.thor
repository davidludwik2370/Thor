package main
import "core:fmt"
pick :: fn($T: typeid, x: T) -> T { x }
outer :: fn($U: typeid, value: U) -> U { pick(U,pick(U,value)) }
main :: proc() {
    fmt.println(outer(bool,false),outer(int,12))
}

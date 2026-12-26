package main
import "core:fmt"
twice :: fn($T:typeid, x:T, y:T = 2) -> T { x+y }
main :: proc() {
    fmt.println(twice(int,3),twice(int,4,5))
}

package main
import "core:fmt"
literal :: fn($T:typeid) -> T { T(3) }
main :: proc() {
    fmt.println(literal(int), literal(i32))
}

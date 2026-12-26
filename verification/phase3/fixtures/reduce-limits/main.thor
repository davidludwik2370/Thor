package main
import "core:fmt"

main :: proc() {
    x := min(i8)
    fmt.println(type_of(x) == i8, type_of(max(u8)) == u8, x,max(u8))
}

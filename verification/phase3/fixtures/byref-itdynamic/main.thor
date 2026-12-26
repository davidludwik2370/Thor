package main
import "core:fmt"
bump :: proc(x: ^int) { x^ += 2 }
main :: proc() {
    a ~:= make([dynamic]int,3)
    for &v in a { bump(&v) }
    fmt.println(a)
}

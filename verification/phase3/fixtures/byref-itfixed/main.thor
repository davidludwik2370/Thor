package main
import "core:fmt"
bump :: proc(x: ^int) { x^ += 2 }
main :: proc() {
    a := [3]int{3,5,9}
    for &v in a { bump(&v) }
    fmt.println(a)
}

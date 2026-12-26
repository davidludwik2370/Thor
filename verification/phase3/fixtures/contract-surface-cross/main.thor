package main
import "core:fmt"

main :: proc() {
    a ~:= make([]int, 2)
    put(a, 10)
    fmt.println(at(a))
}

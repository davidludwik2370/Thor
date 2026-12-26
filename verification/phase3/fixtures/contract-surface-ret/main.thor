package main
import "core:fmt"

@(contract={.return_owned})
digits :: proc(b: bool) -> []int {
    if b { return make([]int, 4) }
    return make([]int, 2)
}

main :: proc() {
    a := digits(true)
    defer delete(a)
    fmt.println(len(a))
}

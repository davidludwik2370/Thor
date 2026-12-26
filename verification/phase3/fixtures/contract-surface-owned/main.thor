package main
import "core:fmt"

@(contract={.return_owned})
fresh :: proc() -> []int { return make([]int, 4) }
@(contract={.take(xs), .return_owned})
move :: proc(xs: []int) -> []int { return xs }

main :: proc() {
    a := fresh()
    b := move(a)
    defer delete(b)
    fmt.println(len(b))
}

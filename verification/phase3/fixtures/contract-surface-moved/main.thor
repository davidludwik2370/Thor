package main
import "core:fmt"

@(contract={.take(xs), .return_owned})
move :: proc(xs: []int) -> []int { return xs }
@(contract={.consume(xs)})
dispose :: proc(xs: []int) { delete(xs) }

main :: proc() {
    a := make([]int, 2)
    a[0] = 3
    b := move(a)
    fmt.println(b[0])
    dispose(b)
}

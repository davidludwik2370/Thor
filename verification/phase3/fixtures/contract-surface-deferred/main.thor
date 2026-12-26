package main
import "core:fmt"

@(contract={.consume(xs)})
dispose :: proc(xs: []int) { defer delete(xs) }

main :: proc() {
    a := make([]int, 2)
    fmt.println(len(a))
    dispose(a)
}

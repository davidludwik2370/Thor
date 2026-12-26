package main
import "core:fmt"
sum :: proc(xs: [3]int) -> int {
    acc := 0
    for x in xs {
        switch x {
        case 1: continue
        case: acc += x
        }
    }
    return acc
}
main :: proc() { fmt.println(sum([1, 2, 3])) }

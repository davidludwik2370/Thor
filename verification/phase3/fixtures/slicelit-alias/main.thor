package main
import "core:fmt"
sum :: proc(xs: []int) -> int {
    total := 0
    for x in xs { total += x }
    return total
}
main :: proc() {
    literal :> []int{1, 2, 3}
    fmt.println(sum(literal))
    fmt.println(literal[1:])
}

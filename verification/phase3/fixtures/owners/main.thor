package main
import "core:fmt"

read :: fn(xs: []int) -> int { xs[0] }
produce :: fn(x: int) -> []int {
    row := make([]int, 1)
    row[0] = x
    return row
}

relay :: fn(x: int) -> []int { produce(x) }

main :: proc() {
    a ~:= relay(4)
    b ~:> relay(8)
    fmt.println(read(a))
    fmt.println(read(b))
}

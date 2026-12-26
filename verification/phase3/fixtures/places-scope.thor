package main
import "core:fmt"
read :: fn(x: int) -> int {
    a ~:= make([]int, 2)
    b ~:= make([]int, 2)
    a[0], b[1] = x, 9
    a, b = b, a
    return a[1] * 10 + b[0]
}
main :: proc() { fmt.println(read(3)) }

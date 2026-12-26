package main
import "core:fmt"

@(contract={.read(left), .read(right)})
in_order :: proc(#ro left, #ro right: []int) -> bool {
    return left[0] < right[0]
}

main :: proc() {
    a ~:= make([]int, 1)
    b ~:= make([]int, 1)
    a[0] = 2
    b[0] = 9
    fmt.println(in_order(a, b))
    fmt.println(in_order(b, a))
    fmt.println(in_order(a, a))
}

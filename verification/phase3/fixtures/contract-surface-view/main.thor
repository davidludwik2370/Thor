package main
import "core:fmt"

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int { return xs[1:] }

main :: proc() {
    a ~:= make([]int, 3)
    a[2] = 13
    b := tail(a)
    fmt.println(b[1])
}

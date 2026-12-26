package main
import "core:fmt"

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int { return xs[1:] }
@(contract={.write(xs)})
put :: proc(xs: []int, x: int) { xs[0] = x }

main :: proc() {
    a ~:= make([]int, 3)
    b := a
    c := tail(b)
    put(c, 32)
    fmt.println(a[1])
}

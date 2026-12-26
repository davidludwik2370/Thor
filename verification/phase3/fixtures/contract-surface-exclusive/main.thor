package main
import "core:fmt"

@(contract={.exclusive(xs), .return_view(xs)})
claim :: proc(xs: []int) -> []int { xs[0] = 5; return xs[:1] }
@(contract={.read(xs)})
at :: proc(xs: []int) -> int { return xs[0] }

main :: proc() {
    a ~:= make([]int, 2)
    b := claim(a)
    fmt.println(at(b))
    fmt.println(a[0])
}

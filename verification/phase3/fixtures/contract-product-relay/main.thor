package main
import "core:fmt"

@(contract={.take(xs), .return_owned})
move :: proc(xs: []int) -> []int { return xs }

@(contract={.return_owned(saved), .read(xs), .return_view(part, xs)})
split :: proc(xs: []int) -> (part: []int, saved: []int) {
    return xs[1:], make([]int, 2)
}

main :: proc() {
    a := make([]int, 3)
    a[1] = 31
    p, s := split(a)
    t := move(s)
    t[1] = 47
    fmt.println(p[0])
    delete(a)
    fmt.println(t[1])
    delete(t)
}

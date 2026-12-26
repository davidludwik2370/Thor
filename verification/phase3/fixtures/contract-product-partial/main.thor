package main
import "core:fmt"

Both :: struct { first, second: []int }

@(contract={.return_owned(r.second), .return_owned(r.first)})
split :: proc() -> (r: Both) {
    fmt.println(len(r.second))
    r.first = make([]int, 1)
    fmt.println(len(r.first))
    delete(r.first)
    r.first, r.second = make([]int, 2), make([]int, 3)
    r.first, r.second = r.second, r.first
    return
}

main :: proc() {
    x := split()
    fmt.println(len(x.first))
    fmt.println(len(x.second))
    delete(x.first)
    delete(x.second)
}

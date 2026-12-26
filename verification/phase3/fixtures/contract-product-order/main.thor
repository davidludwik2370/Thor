package main
import "core:fmt"

Both :: struct { first, second: []int }

@(contract={.return_owned(r.second), .return_owned(r.first)})
split :: proc() -> (r: Both) {
    return Both{second=make([]int, 2), first=make([]int, 3)}
}

main :: proc() {
    x := split()
    fmt.println(len(x.first))
    fmt.println(len(x.second))
    delete(x.first)
    delete(x.second)
}

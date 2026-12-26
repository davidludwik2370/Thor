package main
import "core:fmt"

@(contract={.read(xs), .return_view(xs)})
head :: proc(xs: []int) -> []int {
    return xs[:]
}

main :: proc() {
    items ~:= make([]int, 1)
    items[0] = 23
    a := head(items)
    fmt.println(a[0])
}

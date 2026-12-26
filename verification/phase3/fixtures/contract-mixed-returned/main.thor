package main
import "core:fmt"

@(contract={.take(data) if ok, .owns(rows, data) if ok})
push :: proc(rows: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(rows, data) == 1
}

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int { return xs[1:] }

@(contract={.read(xs)})
first :: proc(#ro xs: []int) -> int { return xs[0] }

main :: proc() {
    rows: [dynamic][]int
    defer delete(rows)
    a := make([]int, 3)
    a[0] = 5
    a[1] = 12
    a[2] = 39
    b := tail(a)
    c := tail(b)
    fmt.println(first(b))
    fmt.println(c[0])
    if !push(&rows, a) { delete(a) }
    for entry in rows { delete(entry) }
}

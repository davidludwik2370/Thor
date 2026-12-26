package main
import "core:fmt"

@(contract={.take(data) if ok, .owns(rows, data) if ok})
push :: proc(rows: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(rows, data) == 1
}

@(contract={.return_owned})
fresh :: proc() -> []int { return make([]int, 2) }

@(contract={.take(xs), .return_owned})
forward :: proc(xs: []int) -> []int { return xs }

@(contract={.consume(xs)})
dispose :: proc(xs: []int) { delete(xs) }

main :: proc() {
    rows: [dynamic][]int
    defer delete(rows)
    a := fresh()
    a[0] = 12
    b := forward(a)
    fmt.println(b[0])
    if !push(&rows, b) { dispose(b) }
    for entry in rows { delete(entry) }
}

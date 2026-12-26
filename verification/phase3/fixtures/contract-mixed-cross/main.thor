package main
import "core:fmt"

@(contract={.take(data) if ok, .owns(rows, data) if ok})
push :: proc(rows: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(rows, data) == 1
}

@(contract={.consume(xs) if ok})
dispose_if :: proc(xs: []int, drop: bool) -> (ok: bool) {
    if drop { delete(xs); return true }
    return false
}

main :: proc() {
    a := make([]int, 2)
    b := make([]int, 2)
    a[0] = 16
    b[0] = 28
    rows: [dynamic][]int
    defer delete(rows)
    inserted := push(&rows, a)
    if !dispose_if(b, inserted) { fmt.println(b[0]); delete(b) }
    if !inserted { delete(a) }
    for entry in rows { delete(entry) }
}

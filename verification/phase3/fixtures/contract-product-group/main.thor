package main
import "core:fmt"

@(contract={.return_owned(saved), .read(xs), .return_view(part, xs)})
split :: proc(xs: []int) -> (part: []int, saved: []int) {
    defer fmt.println(len(saved))
    saved = make([]int, 2)
    part = xs[1:]
    return
}

@(contract={.take(data) if ok, .owns(rows, data) if ok})
push :: proc(rows: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(rows, data) == 1
}

main :: proc() {
    rows: [dynamic][]int
    defer delete(rows)
    a := make([]int, 3)
    a[1] = 31
    p, s := split(a)
    s[1] = 47
    fmt.println(p[0])
    delete(a)
    if push(&rows, s) {
        back := rows[0]
        fmt.println(back[1])
    } else {
        delete(s)
    }
    for entry in rows { delete(entry) }
}

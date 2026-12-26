package main
import "core:fmt"

@(contract={.take(data) if ok, .owns(rows, data) if ok})
push :: proc(rows: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(rows, data) == 1
}

@(contract={.write(dst), .read(src)})
copy_first :: proc(dst: []int, #ro src: []int) {
    dst[0] = src[0]
}

@(contract={.read(xs)})
get_first :: proc(#ro xs: []int) -> int { return xs[0] }

@(contract={.read(xs)})
first :: proc(#ro xs: []int) -> int { return get_first(xs) }

main :: proc() {
    rows: [dynamic][]int
    defer delete(rows)
    a := make([]int, 1)
    a[0] = 12
    b := make([]int, 1)
    defer delete(b)
    b[0] = 39
    fmt.println(first(a))
    copy_first(a, b)
    fmt.println(first(a))
    if !push(&rows, a) { delete(a) }
    for entry in rows { delete(entry) }
}

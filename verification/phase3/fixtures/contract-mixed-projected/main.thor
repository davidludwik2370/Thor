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
first :: proc(#ro xs: []int) -> int { return xs[0] }

@(contract={.read(xs), .return_view(xs)})
tail :: proc(xs: []int) -> []int { return xs[1:] }

main :: proc() {
    rows: [dynamic][]int
    defer delete(rows)
    a := make([]int, 2)
    a[0] = 7
    a[1] = 12
    b := make([]int, 1)
    defer delete(b)
    b[0] = 39
    if push(&rows, a) {
        source := rows[0]
        row := tail(source)
        fmt.println(first(row))
        extra_0 := make([]int, 1)
        if !push(&rows, extra_0) { delete(extra_0) }
        extra_1 := make([]int, 1)
        if !push(&rows, extra_1) { delete(extra_1) }
        extra_2 := make([]int, 1)
        if !push(&rows, extra_2) { delete(extra_2) }
        extra_3 := make([]int, 1)
        if !push(&rows, extra_3) { delete(extra_3) }
        extra_4 := make([]int, 1)
        if !push(&rows, extra_4) { delete(extra_4) }
        extra_5 := make([]int, 1)
        if !push(&rows, extra_5) { delete(extra_5) }
        extra_6 := make([]int, 1)
        if !push(&rows, extra_6) { delete(extra_6) }
        extra_7 := make([]int, 1)
        if !push(&rows, extra_7) { delete(extra_7) }
        copy_first(row, b)
        fmt.println(first(row))
    } else {
        delete(a)
    }
    for entry in rows { delete(entry) }
}

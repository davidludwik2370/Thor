package main
import "core:fmt"

@(contract={.write(dst), .take(data) if ok, .owns(dst, data) if ok})
put :: proc(dst: ^[]int, data: []int, keep: bool) -> (ok: bool) {
    if !keep { return false }
    dst^ = data
    return true
}

@(contract={.take(data) if ok, .owns(list, data) if ok})
push :: proc(list: ^[dynamic][]int, data: []int) -> (ok: bool) {
    return append(list, data) == 1
}

@(contract={.drain(rows)})
clear_rows :: proc(rows: [][]int) {
    for row in rows { delete(row) }
}

main :: proc() {
    saved: []int
    data := make([]int, 1)
    data[0] = 17
    if put(&saved, data, true) {
        fmt.println(saved[0])
        delete(saved)
    } else {
        delete(data)
    }
    list: [dynamic][]int
    defer delete(list)
    next := make([]int, 1)
    if !push(&list, next) { delete(next) }
    for entry in list { delete(entry) }
    rows := make([][]int, 2)
    for i in 0..<len(rows) { rows[i] = make([]int, 1) }
    clear_rows(rows)
    delete(rows)
}

package main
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

main :: proc() {}

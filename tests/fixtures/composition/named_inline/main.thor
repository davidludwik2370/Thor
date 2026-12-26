package main

import "core:fmt"

Row :: [dynamic; 3]int
Grid :: [dynamic; 2]Row

build :: proc(early: bool) -> (rows: Grid, spare: Row) {
    if early do return
    row: Row
    append(&row, 4)
    append(&row, 8)
    append(&rows, row)
    clear(&row)
    append(&rows, row)
    append(&spare, 7)
    defer rows[0][1] = 99
    defer clear(&spare)
    return
}

main :: proc() {
    zero, empty := build(true)
    rows, spare := build(false)
    fmt.println(len(zero), len(empty), len(rows), len(rows[0]), len(rows[1]), rows[0][1], spare[0])
}

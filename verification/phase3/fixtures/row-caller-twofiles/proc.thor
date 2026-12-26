package main
@(contract={.drain(rows)})
clear :: proc(rows: [][]int) {
    for row in rows { delete(row) }
}

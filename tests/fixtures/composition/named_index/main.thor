package main
import "core:fmt"
Board :: [3]int
test :: proc(row: Board, i: int) -> (out: Board) {
    assert(row[i] > 0)
    out[i] = 6
    return
}
main :: proc() {
    b := Board{1,2,3}
    p := test(b, -1)
    fmt.println(p)
}

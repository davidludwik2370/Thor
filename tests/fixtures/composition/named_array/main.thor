package main
import "core:fmt"
N :: 3
Row :: [N]int
Board :: Row
load :: proc(early: bool) -> (board: Board) {
    defer board[0] = 99
    board[0] = 4
    if early do return
    for i in 1..<N { board[i] = i }
    return
}
main :: proc() {
    a := load(true)
    b := load(false)
    fmt.println(a,b)
}

package main

import "core:math/rand"
import "core:fmt"

N :: 3
Board :: [N]int
Deck :: [dynamic; N]int
Dir :: enum { Low, High }

deal :: proc(deck: ^Deck) -> (board: Board) {
    for i in 0..<N { board[i] = pop(deck) }
    return
}

pick :: fn(row: Board) -> (index: int, dir: Dir) {
    best := -1
    for val, i in row {
        if val == 0 do continue
        score :> abs(val)
        if score > best {
            best = score
            index = i
            dir = (val > 0) ? .High : .Low
        }
    }
    assert(row[index] != 0)
    return
}

main :: proc() {
    deck: [dynamic; N]int
    clear(&deck)
    for i in 0..<N { append(&deck, i+1) }
    rand.shuffle(deck[:])
    board := deal(&deck)
    index, dir :> pick(board)
    cutoff := 2
    value :> (dir == .High) ? cutoff < board[index]
                            : cutoff > board[index]
    if value {
        board[index] = 8
    } else {
        board[index] = 0
    }
    fmt.println(value, dir, len(deck))
}

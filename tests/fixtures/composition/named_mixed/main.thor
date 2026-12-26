package main
import "core:fmt"
Row :: [2]int
Pair :: struct { left: int, ok: bool }
load :: proc(early: bool) -> (p: Pair, row: Row, found: bool) {
    p.left = 12
    if early { return }
    row[1] = 2
    p.ok = true
    found = true
    return
}
main :: proc() {
    a,b,c := load(false)
    fmt.println(a.left,a.ok,b,c)
}

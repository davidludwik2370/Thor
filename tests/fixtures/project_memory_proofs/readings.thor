package main
import "core:fmt"
import "core:strings"
import "core:strconv"
import "core:thread"
import "thor:basic"

above :: fn(v: []int) -> (out: [dynamic]int) {
    for x in v { if x > 2 { append(&out, x) } }
    return
}
square :: fn(x: int) -> int { x*x }
bump :: proc(p: ^int) { p^ += 1 }
main :: proc() {
    readings: [4]int = {1,3,5,2}
    chosen ~:= above(readings[:])
    squares ~:= basic.pmap(chosen[:],square, workers=2)
    words := strings.fields("7 11")
    defer delete(words)
    n, ok := strconv.parse_int(words[1])
    if !ok { panic("reading") }
    frontier: [dynamic]^int
    defer delete(frontier)
    append(&frontier, &readings[2])
    p := pop(&frontier)
    before := p^
    a := thread.create_and_start_with_poly_data(&readings[0],bump)
    b := thread.create_and_start_with_poly_data(&readings[3],bump)
    if a != nil {thread.join(a); thread.destroy(a)}
    if b != nil {thread.join(b); thread.destroy(b)}
    fmt.println(squares[0], squares[1], n, before, readings[0], readings[3])
}

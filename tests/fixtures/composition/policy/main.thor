package main
import "core:fmt"
sq :: fn(x: int) -> int { x*x }
triple :: proc(x: int) -> int { return x*3 }
held :: fn(x: int) -> int { return #runtime (x+1) }
main :: proc() {
    a := sq(#runtime sq(2))
    b := sq(held(3))
    c := sq(triple(2))
    d := #runtime sq(sq(2))
    e := sq(sq(2))
    fmt.println(a,b,c,d,e)
}

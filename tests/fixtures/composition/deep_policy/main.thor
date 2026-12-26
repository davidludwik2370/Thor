package main
import "core:fmt"
sq :: fn(x: int) -> int { x*x }
triple :: proc(x: int) -> int { return x*3 }
held :: fn(x: int) -> int { return #runtime (x+1) }
main :: proc() {
    a := #run sq(sq(triple(2)))
    b := #runtime sq(#run sq(2))
    c := sq(#run triple(2))
    d := sq(held(sq(2)))
    fmt.println(a,b,c,d)
}

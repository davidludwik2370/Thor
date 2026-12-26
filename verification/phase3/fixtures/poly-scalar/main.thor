package main
import "core:fmt"
twice :: fn(x: $A) -> A { x+x }
keep :: fn(v: $T, f: fn(T) -> T) -> T { f(f(v)) }
flip :: fn(x: bool) -> bool { !x }
FOUR :: #run keep(1, twice)
main :: proc() {
    fmt.println(keep(true, flip), keep(3,twice), FOUR)
}

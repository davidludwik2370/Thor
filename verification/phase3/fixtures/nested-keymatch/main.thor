package main
import "core:fmt"
outer :: proc($N:int, $M:int) -> int { sub :: proc() -> int {return N-M}; return sub() }
main :: proc() {
    fmt.println(outer(2,6),outer(6,2))
}

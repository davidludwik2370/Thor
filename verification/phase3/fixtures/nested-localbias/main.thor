package main
import "core:fmt"
outer :: proc() -> int { N :: 3; add :: fn(x:int) -> int {return x+N}; return add(4) }
main :: proc() {
    fmt.println(outer())
}

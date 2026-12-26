package main
import "core:fmt"
first :: proc() -> int { inc :: proc(x:int) -> int {return x+1}; return inc(5) }
second :: proc() -> int { inc :: proc(x:int) -> int {return x+2}; return inc(5) }
main :: proc() {
    fmt.println(first(),second())
}

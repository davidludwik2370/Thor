package main
import "core:fmt"
LAST :: add(SECOND, 4)
FIRST :: add(1, 2)
SECOND :: add(FIRST, FIRST)
add :: fn(a, b: int) -> int { a+b }
main :: proc() { fmt.println(FIRST, SECOND, LAST) }

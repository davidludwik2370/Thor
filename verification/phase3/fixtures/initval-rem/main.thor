package main
import "core:fmt"
r :: fn(x: int) -> int { x % 3 }
A :: [r(x) for x in -4..<4]
main :: proc(){fmt.println(A, r(-7), r(7))}

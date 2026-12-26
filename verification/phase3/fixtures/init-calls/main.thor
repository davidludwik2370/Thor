package main
import "core:fmt"
INC :: plus_one(3)
SQUARE :: #run square(INC)
plus_one :: fn(x: int) -> int { x + 1 }
square :: proc(x: int) -> int { return x*x }
main :: proc() { fmt.println(INC, SQUARE) }

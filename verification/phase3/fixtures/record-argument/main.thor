package main
import "core:fmt"
Point :: struct { x, y: int }
show :: proc(p: [2]Point) { fmt.println(p[1].y) }
main :: proc() { show([2]Point{{3, 4}, {1, 2}}) }

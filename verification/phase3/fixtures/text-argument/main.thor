package main
import "core:fmt"
show :: proc(x: [2]string) { fmt.println(x) }
main :: proc() { show([2]string{"a", "b"}) }

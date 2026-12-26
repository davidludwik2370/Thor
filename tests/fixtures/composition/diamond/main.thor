package main
import f "first"
import s "second"
import "core:fmt"
main :: proc() { fmt.println(f.result(3), s.result(5)) }

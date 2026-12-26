package main
import f "alpha/lib"
import s "beta/lib"
import "core:fmt"
main :: proc() { fmt.println(f.result(3), s.result(5)) }

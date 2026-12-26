package main
import "core:fmt"
echo :: fn(n: $T) -> T { n }
keep :: fn(x: $T, f: fn(T) -> T) -> T { f(x) }
main :: proc() { fmt.println(keep(1, echo), keep(false,echo)) }

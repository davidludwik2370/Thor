package main
import "core:fmt"
mark :: proc(n: int) -> int { fmt.println(n); return n }
id :: fn(n: $T) -> T { n }
choose :: fn(a: $T, b: T, cb: fn(T) -> T) -> T { cb(a+b) }
main :: proc() {
    fmt.println(choose(cb=id, b=mark(2), a=mark(7)))
}

package main
import "core:fmt"

Transform :: fn(x: int) -> int
Alias :: Transform

square :: fn(x: $T) -> T { x*x }
add_one :: fn(x: int) -> int { x+1 }
apply :: fn(x: $T, callback: fn(T) -> T) -> T { callback(x) }
relay :: fn(x: int, target: Alias) -> int { apply(x, target) }
optional :: fn(x: int, target: Alias) -> int {
    if target == nil { return x }
    return target(x)
}
mark :: proc(x: int) -> int {
    fmt.println(x)
    return x
}
main :: proc() {
    n := 4
    cb: Alias = square
    old := cb
    if n > 1 { cb = add_one }
    fmt.println(relay(n, cb))
    fmt.println(apply(n, old))
    fmt.println(optional(n, nil))
    fmt.println(#run apply(7, square))
    fmt.println(cb(mark(8)))
}

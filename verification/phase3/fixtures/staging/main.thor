package main

import "core:fmt"

inc :: proc(x: int) -> int { return x + 1 }
choose :: fn(flag: bool, a, b: $T) -> T {
    if flag { return a }
    b
}
is_zero :: fn(x: int) -> bool { x == 0 }

main :: proc() {
    base :> #run from_helper(4)
    value := #run inc(#run choose(true, 8, 10))
    if #run is_zero(1) {
        value = #run inc(base)
    }
    if false && #run is_zero(base) { value = 0 }
    for false { value = #run inc(base) }
    fmt.println(base)
    fmt.println(value)
    fmt.println(#runtime inc(value))
}

from_helper :: proc(x: int) -> int {
    return x + #run inc(1)
}

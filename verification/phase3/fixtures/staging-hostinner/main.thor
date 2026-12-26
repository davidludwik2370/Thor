package main
import "core:fmt"
inc :: fn(n: int) -> int { n+1 }
combine :: fn(n: int) -> int {
    a := #run inc(1)
    return a + n
}
main :: proc() {
    a := #run combine(3)
    fmt.println(a)
}

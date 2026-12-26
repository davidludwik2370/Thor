package main
import "core:fmt"
Op :: fn(n: int) -> int
twice :: fn(n: int) -> int { n+n }
triple :: fn(n: int) -> int { n*3 }
apply :: fn(x: int, f: Op) -> int { f(x) }
main :: proc() {
    f: Op = twice
    saved := f
    if apply(3, f) == 6 { f = triple }
    fmt.println(saved(4), f(4), apply(7, f))
}

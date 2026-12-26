package main
import "core:fmt"
Mirror :: Op
Op :: fn(x: int) -> int
double :: fn(x: int) -> int { x+x }
run :: fn(f: Mirror, n: int) -> int { f(n) }
pass :: fn(n: int, f: Op) -> int { run(f, n) }
main :: proc() {
    first :> double
    fmt.println(pass(6, first))
}

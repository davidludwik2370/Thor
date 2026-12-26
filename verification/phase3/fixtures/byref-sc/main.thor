package main
import "core:fmt"
square :: proc(n: int) -> int { return n*n }
adjusted :: proc(n: int) -> int { return square(n)+1 }
calculate :: fn(n: int) -> int { return adjusted(n) }
COMPILED :: calculate(3)
#assert(COMPILED == 10)
main :: proc() {
    x := 4
    fmt.println(COMPILED, calculate(x))
}

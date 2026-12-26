package main
import "core:fmt"
Kind :: distinct int
choose :: proc(x: $T, $N: int) -> T where T in [Kind, bool], N in 2..<5 { return x }
main :: proc() {
    fmt.println(int(choose(Kind(9), 2)))
}

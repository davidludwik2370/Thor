package main
import "core:fmt"
Alias :: int
choose :: proc(x: $T, $N: int) -> T where T in [Alias, bool] && N in 2..<5 { return x }
main :: proc() {
    fmt.println(choose(9, 2))
}

package main
import "core:fmt"
step :: proc($s: string, $n: int) -> string { return s * n }
base :: "x" + "y"
main :: proc() {
    fmt.println(step(base, 2), step("ab", 0))
    fmt.println(step(n=1, s="ok"))
}

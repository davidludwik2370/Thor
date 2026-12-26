package main
import "core:fmt"
triple :: fn(n: int) -> int { 3*n }
sum :: fn(n: int) -> int {
    if n <= 0 { return 0 }
    return triple(n) + sum(n-1)
}
S :: #run sum(4)
main :: proc() { fmt.println(S, sum(2)) }

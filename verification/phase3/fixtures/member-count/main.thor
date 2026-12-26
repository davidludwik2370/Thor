package main
import "core:fmt"
mark :: proc(x: int) -> int { fmt.println(x); return x }
main :: proc() {
    fmt.println(mark(1) in mark(2)..<mark(3))
    fmt.println(mark(3) in mark(2)..=mark(3))
    fmt.println(3 not_in (1..<3))
    fmt.println(1 in 1..=1)
    fmt.println(1 in 1..<1)
    fmt.println(5 in 10..=2)
    n := 3
    fmt.println(n + 1 in 1+2..<n*2 && n != 5)
    fmt.println(0 in -1..1)
    fmt.println(9223372036854775807 in 1..=9223372036854775807)
}

package main
import "core:fmt"
evaluate :: fn(a: int, b: int = 2 + 3, enabled: bool = true) -> int {
    if enabled { return a * b }
    return a - b
}
main :: proc() {
    b := 14
    fmt.println(evaluate(b))
    fmt.println(evaluate(b=4, a=1))
    fmt.println(evaluate(enabled=false, a=b))
    fmt.println(evaluate(10, enabled=false))
}

package main
import "core:fmt"
import "core:math" // keep this note

bump :: proc(x: int) -> int { return x+1 }

main :: proc() {
    // @(unused) and proc in this comment must survive
    spare := 0
    value := bump(41);
    fmt.println(value)
}

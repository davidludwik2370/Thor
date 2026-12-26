package main
import "core:fmt"
 // keep this note

bump :: fn(x: int) -> int { return x+1 }

main :: proc() {
    // @(unused) and proc in this comment must survive
    @(unused) spare := 0
    value :> bump(41)
    fmt.println(value)
}

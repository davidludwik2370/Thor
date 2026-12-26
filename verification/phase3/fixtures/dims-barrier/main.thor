package main
import "core:fmt"
square :: fn(x:int) -> int { x*x }
keep :: fn(x:int) -> int { #runtime (square(x)+1) }
visit :: proc() -> int { fmt.println("visit"); return 3 }
main :: proc() {
    fmt.println(square(#runtime visit()), #runtime keep(2))
}

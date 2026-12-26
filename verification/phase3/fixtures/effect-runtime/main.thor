package main
import "core:fmt"
g :: fn(n:int) -> string { f"hi{n}" }
run :: proc() -> int { x ~:= #run g(2); return len(x) }
main :: proc() {
    fmt.println(run())
}

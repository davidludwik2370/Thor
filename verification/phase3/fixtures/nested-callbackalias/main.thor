package main
import "core:fmt"

main :: proc() {
    f :: proc(x:int) -> int {return x+5}
    use :: proc(x:int) -> int {return alias(x)}
    alias :: f
    fmt.println(use(7))
}

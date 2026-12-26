package main
import "core:fmt"

main :: proc() {
    use :: proc(y:int) -> int {return call(y)}
    call :: proc(x:int) -> int {return x+3}
    fmt.println(use(4))
}

package main
import "core:fmt"

main :: proc() {
    N :: M+2
    M :: K*2
    K :: 3
    plus :: proc(y:int) -> int {return N+y}
    fmt.println(plus(4))
}

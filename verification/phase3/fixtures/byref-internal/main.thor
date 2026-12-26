package main
import "core:fmt"
adjust :: proc(p: ^int, other: int) { n := other+1; p^ = n*2 }
calc :: fn(x: int) -> int { y := 0; adjust(&y,x); return y }
main :: proc() {
    x := 5
    fmt.println(calc(x))
}

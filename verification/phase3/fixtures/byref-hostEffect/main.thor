package main
import "core:fmt"
change :: proc(p: ^int) -> int { p^ = 9; return 3 }
calc :: fn(x: int) -> int { n := x; n += change(&n); return n }
C :: #run calc(4)
main :: proc() {
    x := 5
    fmt.println(C, calc(x))
}

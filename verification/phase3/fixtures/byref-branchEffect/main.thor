package main
import "core:fmt"
change :: proc(p: ^int, flag: bool) -> int { if flag { p^ = 9 }; return 3 }
calc :: fn(x: int, b: bool) -> int { n := x; n -= change(&n, b); return n }
main :: proc() {
    x := 5
    fmt.println(calc(x, true),calc(x, false))
}

package main
import "core:fmt"
change :: proc(p: ^int) -> int { p^ = 9; return 3 }
main :: proc() {
    x := 5
    x = x + change(&x)
    fmt.println(x)
}

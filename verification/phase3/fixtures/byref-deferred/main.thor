package main
import "core:fmt"
change :: proc(p: ^int) -> int { p^ = 9; return 3 }
apply :: proc(a: ^int) { defer a^ += change(a); a^ = 4 }
main :: proc() {
    x := 5
    apply(&x)
    fmt.println(x)
}

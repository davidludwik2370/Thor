package main
import "core:fmt"
change :: proc(p: ^int) -> int { p^ = 9; return 3 }
which :: proc(i: ^int) -> int { i^ += 1; return i^-1 }
main :: proc() {
    x := [2]int{5,4}
    i := 0
    x[which(&i)] -= change(&x[0])
    fmt.println(x,i)
}

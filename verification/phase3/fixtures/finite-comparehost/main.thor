package main
import "core:fmt"
change :: proc(a: []int) -> [2]int { a[1] = 8; return [4,5] }
read_it :: proc() -> bool { a := [4,5]; return a == change(a[:]) }
C :: #run read_it()
main :: proc() {
    fmt.println(C,read_it())
}

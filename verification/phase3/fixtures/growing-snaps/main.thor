package main
import "core:fmt"
f :: proc(before: [dynamic]int, n: int, after: [dynamic]int) { fmt.println(before,n,after) }
main :: proc() {
    a ~:= make([dynamic]int, 1, 4)
    f(a,append(&a,2),a)
}

package main
import "core:fmt"
f :: proc(before: [dynamic]int, n: int, after: [dynamic]int) { fmt.println(before,n,after) }
main :: proc() {
    a ~:= make([dynamic]int, 1, 4)
    f(before=a,n=append(&a,2),after=a)
}

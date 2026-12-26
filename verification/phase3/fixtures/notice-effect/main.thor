package main
import "core:fmt"

announce :: proc() -> int {fmt.println("hello");return 2}
main :: proc() {
    @(unused)
    answer:=announce()
    fmt.println("bye")
}

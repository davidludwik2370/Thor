package main
import "core:fmt"
l :: fn(n:int) -> string { f"v{n}" }
C :: #run l(3)
main :: proc() {
    fmt.println(C)
}

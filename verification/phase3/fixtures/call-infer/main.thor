package main
import "core:fmt"
show :: proc(x: int, score := 2 * 4, msg := "score") {
    fmt.println(msg)
    fmt.println(x * score)
}
main :: proc() {
    show(3)
    show(5, 3, "overridden")
}

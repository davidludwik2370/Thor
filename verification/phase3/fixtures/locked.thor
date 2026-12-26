package main
import "core:fmt"
main :: proc() {
    x : int > 7
    if x == 0 {
        x = 1
    }
    fmt.println(x)
}

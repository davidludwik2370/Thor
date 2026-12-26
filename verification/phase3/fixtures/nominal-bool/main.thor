package main
import "core:fmt"
Mode :: distinct bool
main :: proc() {
    x := Mode(true)
    fmt.println(x, !x)
}

package main
import "core:fmt"
Mode :: distinct bool
main :: proc() {
    v := Mode(false)
    v = !v
    fmt.println(v)
}

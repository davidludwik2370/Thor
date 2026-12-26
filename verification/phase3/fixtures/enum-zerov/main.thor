package main
import "core:fmt"
Mode :: enum i16 {low = -3, first, high = 12, next}
main :: proc() {
    x : Mode
    fmt.println(x, int(x), Mode(8))
}

package main
import "core:fmt"
Mode :: enum i16 {low = -3, first, high = 12, next}
main :: proc() {
    x : Mode = .first
    fmt.println(int(x), int(Mode.next), i16(Mode.low), x)
}

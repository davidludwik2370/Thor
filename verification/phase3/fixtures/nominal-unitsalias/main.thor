package main
import "core:fmt"
import t "core:time"
Span :: t.Duration
Second :: distinct Span
main :: proc() {
    x := Span(60000000000)
    y := Second(x)
    fmt.println(x,y,t.duration_seconds(x))
}

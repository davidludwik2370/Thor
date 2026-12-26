package main
import "core:fmt"
import t "core:time"
Elapsed :: t.Duration
scale :: proc(d:Elapsed)->t.Duration {return d * 4}
main :: proc() {
    v := t.Duration(-125000000)
    fmt.println(t.duration_seconds(scale(v)),int(t.Minute))
}

package main
import "core:fmt"
import "core:time"
seconds :: fn(value: time.Duration) -> f64 { return time.duration_seconds(value) }
main :: proc() {
    duration := time.Second
    fmt.println(seconds(duration)==1)
}

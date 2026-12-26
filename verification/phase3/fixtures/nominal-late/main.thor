package main
import "core:fmt"
import "core:time"
main :: proc() {
    v := time.Duration(9007199254740995)
    fmt.println(f64(v)/1e9 == time.duration_seconds(v), f64(-v)/1e9 == time.duration_seconds(-v))
}

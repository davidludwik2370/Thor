package main
import "core:fmt"
import "core:time"
delta :: proc(d:time.Duration)->(v:time.Duration) {v=d-time.Second; return}
main :: proc() {
    fmt.println(delta(time.Hour))
}

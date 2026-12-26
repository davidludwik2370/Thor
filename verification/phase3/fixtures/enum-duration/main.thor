package main
import "core:fmt"
import "core:time"
Time :: struct {d:time.Duration, size:int}
main :: proc() {
    r:=Time{1000,4}
    fmt.println(r.d, r.size)
}
